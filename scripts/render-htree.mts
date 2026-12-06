#!/usr/bin/env -S npx tsx
/**
 * Evaluate a Barker Iota bit-code (ASCII 0/1 or packed "IOTA" binary) or a
 * MicroHs combinator closure (.json) with Combinate's call-by-need graph
 * reducer, and render its H-tree to SVG and PNG.
 *
 * Accepts a file path or '-' (stdin). Auto-detects packed "IOTA" binary
 * (4-byte magic "IOTA" + 8-byte big-endian uint64 bit length + MSB-first
 * packed bit bytes, zero-padded), ASCII 0/1 bitstrings, and JSON closures.
 *
 * Zero hardcoded paths: pass --combinate-dir DIR or set COMBINATE_DIR.
 */
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { dirname, extname, join, resolve } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

const PAPER = "#ffffff";
const INK = "#111111";
const RED = "#cc2222";
const DIM = "#5a5a5a";
const IOTA_MAGIC = Buffer.from("IOTA", "ascii");

type Format = "auto" | "iota" | "bin" | "json";
type Mode = "halt" | "total" | "raw";
type Expect = "iota" | "K" | "diverge" | "true" | "false" | "any";

interface Opts {
  combinateDir?: string;
  cwd: string;
  format: Format;
  outPrefix?: string;
  width: number;
  height?: number;
  lod?: number;
  fuel: number;
  mode: Mode;
  expect: Expect;
  doEval: boolean;
  doRender: boolean;
  input?: string;
}

interface Node {
  id: number;
  kind: "iota" | "comb" | "free" | "app";
  sym?: string;
  name?: string;
  fn?: Node;
  arg?: Node;
}

function usage(): never {
  console.error(
    "usage: tsx render-htree.mts [--combinate-dir DIR] [--format auto|iota|bin|json] [--out-prefix PATH] [--width N] [--height N] [--lod PX] [--fuel N] [--mode halt|total|raw] [--expect iota|K|diverge|true|false|any] [--no-eval] [--no-render] INPUT",
  );
  process.exit(2);
}

function parseArgs(argv: string[]): Opts {
  const opts: Opts = {
    cwd: process.cwd(),
    format: "auto",
    width: 2400,
    fuel: 5_000_000,
    mode: "raw",
    expect: "any",
    doEval: true,
    doRender: true,
  };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i]!;
    const need = (flag: string): string => {
      const v = argv[++i];
      if (v === undefined) {
        console.error(`render-htree: missing value for ${flag}`);
        usage();
      }
      return v;
    };
    switch (a) {
      case "--combinate-dir":
        opts.combinateDir = need(a);
        break;
      case "--cwd":
        opts.cwd = need(a);
        break;
      case "--format": {
        const f = need(a);
        if (f !== "auto" && f !== "iota" && f !== "bin" && f !== "json") {
          throw new Error(`invalid --format: ${f}`);
        }
        opts.format = f;
        break;
      }
      case "--out-prefix":
        opts.outPrefix = need(a);
        break;
      case "--width":
        opts.width = Number(need(a));
        if (!Number.isFinite(opts.width) || opts.width <= 0) throw new Error("invalid --width");
        break;
      case "--height":
        opts.height = Number(need(a));
        if (!Number.isFinite(opts.height) || opts.height <= 0) throw new Error("invalid --height");
        break;
      case "--lod":
        opts.lod = Number(need(a));
        if (!Number.isFinite(opts.lod) || opts.lod < 0) throw new Error("invalid --lod");
        break;
      case "--fuel":
        opts.fuel = Number(need(a));
        if (!Number.isFinite(opts.fuel) || opts.fuel <= 0) throw new Error("invalid --fuel");
        break;
      case "--mode": {
        const m = need(a);
        if (m !== "halt" && m !== "total" && m !== "raw") throw new Error(`invalid --mode: ${m}`);
        opts.mode = m;
        break;
      }
      case "--expect": {
        const e = need(a);
        if (e !== "iota" && e !== "K" && e !== "diverge" && e !== "true" && e !== "false" && e !== "any") {
          throw new Error(`invalid --expect: ${e}`);
        }
        opts.expect = e;
        break;
      }
      case "--no-eval":
        opts.doEval = false;
        break;
      case "--no-render":
        opts.doRender = false;
        break;
      case "-h":
      case "--help":
        usage();
      default:
        if (a !== "-" && a.startsWith("-")) {
          console.error(`render-htree: unknown option: ${a}`);
          usage();
        }
        if (opts.input !== undefined) {
          console.error(`render-htree: unexpected extra positional argument: ${a}`);
          usage();
        }
        opts.input = a;
    }
  }
  if (!opts.input) {
    console.error("render-htree: missing INPUT path or '-'");
    usage();
  }
  return opts;
}

function hasIotaMagic(buf: Buffer): boolean {
  return buf.length >= 4 && buf.subarray(0, 4).equals(IOTA_MAGIC);
}

function unpackIotaBin(buf: Buffer): string {
  if (buf.length < 12 || !hasIotaMagic(buf)) {
    throw new Error("invalid packed IOTA binary: missing 12-byte IOTA header");
  }
  const bitLenBig = buf.readBigUInt64BE(4);
  if (bitLenBig === 0n || bitLenBig > BigInt(Number.MAX_SAFE_INTEGER)) {
    throw new Error(`invalid packed IOTA bit length: ${bitLenBig.toString()}`);
  }
  const bitLen = Number(bitLenBig);
  const expectedPayload = Math.ceil(bitLen / 8);
  const actualPayload = buf.length - 12;
  if (actualPayload !== expectedPayload) {
    throw new Error(
      `invalid packed IOTA binary: expected ${expectedPayload} payload bytes for ${bitLen} bits, got ${actualPayload}`,
    );
  }
  const rem = bitLen % 8;
  if (rem !== 0) {
    const lastByte = buf[12 + expectedPayload - 1]!;
    const padMask = (1 << (8 - rem)) - 1;
    if ((lastByte & padMask) !== 0) {
      throw new Error("invalid packed IOTA binary: non-zero trailing padding bits");
    }
  }
  const chars = new Array<string>(bitLen);
  let out = 0;
  for (let bi = 0; bi < expectedPayload; bi++) {
    const byte = buf[12 + bi]!;
    for (let bit = 7; bit >= 0 && out < bitLen; bit--) {
      chars[out++] = ((byte >> bit) & 1) === 1 ? "1" : "0";
    }
  }
  return chars.join("");
}

function treeMetrics(root: Node): { leaves: number; apps: number; depth: number } {
  let leaves = 0;
  let apps = 0;
  let maxDepth = 0;
  const stack: Array<[Node, number]> = [[root, 0]];
  while (stack.length) {
    const [n, d] = stack.pop()!;
    if (d > maxDepth) maxDepth = d;
    if (n.kind === "app") {
      apps++;
      stack.push([n.fn!, d + 1], [n.arg!, d + 1]);
    } else {
      leaves++;
    }
  }
  return { leaves, apps, depth: maxDepth };
}

function renderSvg(
  layoutHTree: (root: Node) => {
    pos: Map<number, { x: number; y: number }>;
    scale?: Map<number, number>;
    minX: number;
    minY: number;
    width: number;
    height: number;
  },
  root: Node,
  svgW: number,
  svgH: number,
  minArmPx: number,
  pad = 40,
): { svg: string; layoutMs: number; svgMs: number; totalNodes: number; drawnNodes: number; culledSubtrees: number } {
  const t0 = performance.now();
  const { pos, scale, minX, minY, width, height } = layoutHTree(root);
  const t1 = performance.now();
  const s = Math.min((svgW - 2 * pad) / (width || 1), (svgH - 2 * pad) / (height || 1));
  const tx = (x: number): number => (x - minX) * s + (svgW - width * s) / 2;
  const ty = (yy: number): number => (yy - minY) * s + (svgH - height * s) / 2;
  const at = (n: Node): { x: number; y: number } => {
    const p = pos.get(n.id)!;
    return { x: tx(p.x), y: ty(p.y) };
  };
  const sc = (n: Node): number => scale?.get(n.id) ?? 1;

  const edges: string[] = [];
  const nodes: string[] = [];
  const seen = new Set<number>();
  let culledSubtrees = 0;
  const stack: Array<[Node, number]> = [[root, 0]];
  while (stack.length) {
    const [n, depth] = stack.pop()!;
    if (seen.has(n.id)) continue;
    seen.add(n.id);
    const p = at(n);
    const k = sc(n);
    if (n.kind === "app") {
      const f = at(n.fn!);
      const a = at(n.arg!);
      if (minArmPx > 0) {
        const armPx = Math.hypot(f.x - p.x, f.y - p.y);
        if (armPx < minArmPx) {
          nodes.push(
            `<circle cx="${p.x.toFixed(2)}" cy="${p.y.toFixed(2)}" r="${Math.max(0.35, 1.5 * k).toFixed(2)}" fill="${RED}" opacity="0.65"/>`,
          );
          culledSubtrees++;
          continue;
        }
      }
      const col = depth % 2 === 0 ? INK : RED;
      const sw = (2 * k).toFixed(3);
      edges.push(
        `<line x1="${p.x.toFixed(2)}" y1="${p.y.toFixed(2)}" x2="${f.x.toFixed(2)}" y2="${f.y.toFixed(2)}" stroke="${col}" stroke-width="${sw}" stroke-linecap="round"/>`,
      );
      edges.push(
        `<line x1="${p.x.toFixed(2)}" y1="${p.y.toFixed(2)}" x2="${a.x.toFixed(2)}" y2="${a.y.toFixed(2)}" stroke="${col}" stroke-width="${sw}" stroke-linecap="round" stroke-dasharray="${(5 * k).toFixed(3)} ${(3.5 * k).toFixed(3)}"/>`,
      );
      nodes.push(`<circle cx="${p.x.toFixed(2)}" cy="${p.y.toFixed(2)}" r="${(1.8 * k).toFixed(3)}" fill="${DIM}"/>`);
      stack.push([n.arg!, depth + 1], [n.fn!, depth + 1]);
    } else {
      nodes.push(`<circle cx="${p.x.toFixed(2)}" cy="${p.y.toFixed(2)}" r="${(4.6 * k).toFixed(3)}" fill="${RED}"/>`);
    }
  }
  const svg = `<svg xmlns="http://www.w3.org/2000/svg" width="${svgW}" height="${svgH}" viewBox="0 0 ${svgW} ${svgH}" style="background:${PAPER}">${edges.join("")}${nodes.join("")}</svg>`;
  const t2 = performance.now();
  return { svg, layoutMs: t1 - t0, svgMs: t2 - t1, totalNodes: pos.size, drawnNodes: seen.size, culledSubtrees };
}

async function main(): Promise<void> {
  const opts = parseArgs(process.argv.slice(2));
  const here = dirname(fileURLToPath(import.meta.url));
  const combinateDir = resolve(opts.combinateDir ?? process.env.COMBINATE_DIR ?? resolve(here, "../../Combinate"));

  const modUrl = (rel: string): string => pathToFileURL(join(combinateDir, rel)).href;
  const termMod = await import(modUrl("src/core/term.ts"));
  const mhsMod = await import(modUrl("src/core/mhs.ts"));
  const graphMod = await import(modUrl("src/core/graph.ts"));
  const valueMod = await import(modUrl("src/core/value.ts"));
  const layoutMod = await import(modUrl("src/core/layouts/index.ts"));

  const isStdin = opts.input === "-";
  const inPath = isStdin ? "<stdin>" : resolve(opts.cwd, opts.input!);
  const rawBuf = isStdin ? readFileSync(0) : readFileSync(inPath);
  if (rawBuf.length === 0) {
    throw new Error(`empty input: ${inPath}`);
  }

  let detected: "iota" | "bin" | "json";
  if (opts.format !== "auto") {
    detected = opts.format;
  } else if (hasIotaMagic(rawBuf)) {
    detected = "bin";
  } else if (!isStdin && extname(inPath) === ".json") {
    detected = "json";
  } else {
    const trimmed = rawBuf.subarray(0, 64).toString("utf8").trimStart();
    detected = trimmed.startsWith("{") ? "json" : "iota";
  }

  let root: Node;
  if (detected === "bin") {
    const bits = unpackIotaBin(rawBuf);
    root = termMod.decode(bits);
  } else if (detected === "iota") {
    const bits = rawBuf.toString("utf8").replace(/\s+/g, "");
    root = termMod.decode(bits);
  } else {
    const raw = JSON.parse(rawBuf.toString("utf8")) as { status: string; root: string; defs: unknown[] };
    const res = mhsMod.combinatorsToTree(raw.defs, raw.root);
    if ("error" in res) throw new Error(res.error);
    root = res.tree;
  }

  const m = treeMetrics(root);
  const distinct = layoutMod.countNodes(root);
  console.log(
    `[combinate] input=${inPath} format=${detected} leaves=${m.leaves} apps=${m.apps} distinctNodes=${distinct} depth=${m.depth}`,
  );

  if (opts.doEval) {
    const t0 = performance.now();
    const ev = graphMod.evalShared(root, opts.fuel, detected === "json");
    const t1 = performance.now();
    const nfStr = ev.done ? termMod.sexp(ev.term) : "<diverged>";
    const boolVal = ev.done && opts.mode === "raw" ? valueMod.matchBool(ev.term) : null;
    const isSingleIota = ev.done && ev.term.kind === "iota";
    const isCombK = ev.done && ev.term.kind === "comb" && ev.term.sym === "K";
    console.log(
      `[combinate] evalShared: done=${ev.done} steps=${ev.steps} time=${(t1 - t0).toFixed(1)}ms nf=${nfStr}` +
        (opts.mode === "raw" ? ` matchBool=${String(boolVal)}` : ""),
    );

    if (opts.expect !== "any") {
      let ok = false;
      switch (opts.expect) {
        case "iota":
          ok = isSingleIota;
          break;
        case "K":
          ok = isCombK;
          break;
        case "diverge":
          ok = !ev.done;
          break;
        case "true":
          ok = opts.mode === "raw" ? boolVal === true : isSingleIota;
          break;
        case "false":
          ok = opts.mode === "halt" ? !ev.done : opts.mode === "total" ? isCombK : boolVal === false;
          break;
      }
      if (!ok) {
        console.error(
          `[combinate] FAIL: expected ${opts.expect} (mode=${opts.mode}), got done=${ev.done} nf=${nfStr} matchBool=${String(boolVal)}`,
        );
        process.exit(1);
      }
      console.log(`[combinate] VERIFIED: expect=${opts.expect} PASS`);
    }
  }

  if (opts.doRender) {
    const defaultPrefix = isStdin
      ? resolve(opts.cwd, "iota-htree")
      : inPath.replace(/\.(iotabin|iota|json)$/, "");
    const outPrefix = resolve(opts.cwd, opts.outPrefix ?? defaultPrefix);
    mkdirSync(dirname(outPrefix), { recursive: true });
    const pngW = opts.width;
    const pngH = opts.height ?? opts.width;
    const dpr = 2;
    const svgW = Math.max(1, Math.round(pngW / dpr));
    const svgH = Math.max(1, Math.round(pngH / dpr));
    const minArmPx = opts.lod ?? (m.leaves > 50_000 ? 0.25 : 0);

    const { svg, layoutMs, svgMs, totalNodes, drawnNodes, culledSubtrees } = renderSvg(
      layoutMod.layoutHTree,
      root,
      svgW,
      svgH,
      minArmPx,
    );
    const svgPath = `${outPrefix}.svg`;
    writeFileSync(svgPath, svg);
    console.log(
      `[combinate] SVG: ${svgPath} (${(svg.length / 1024).toFixed(1)} KB, totalNodes=${totalNodes}, drawnNodes=${drawnNodes}, culledSubtrees=${culledSubtrees}, lod=${minArmPx}px, layout=${layoutMs.toFixed(1)}ms, svg=${svgMs.toFixed(1)}ms)`,
    );

    const require = createRequire(join(combinateDir, "package.json"));
    const { chromium } = require("playwright-core") as {
      chromium: {
        launch: (opts: { headless: boolean }) => Promise<{
          newPage: (opts: { viewport: { width: number; height: number }; deviceScaleFactor: number }) => Promise<{
            setContent: (html: string, opts: { waitUntil: string }) => Promise<void>;
            screenshot: (opts: { clip: { x: number; y: number; width: number; height: number } }) => Promise<Buffer>;
          }>;
          close: () => Promise<void>;
        }>;
      };
    };

    const tPng0 = performance.now();
    const browser = await chromium.launch({ headless: true });
    const page = await browser.newPage({ viewport: { width: svgW, height: svgH }, deviceScaleFactor: dpr });
    await page.setContent(`<!doctype html><html><head><style>*{margin:0;padding:0;}</style></head><body>${svg}</body></html>`, {
      waitUntil: "load",
    });
    const pngBuf = await page.screenshot({ clip: { x: 0, y: 0, width: svgW, height: svgH } });
    const pngPath = `${outPrefix}.png`;
    writeFileSync(pngPath, pngBuf);
    await browser.close();
    const tPng1 = performance.now();
    console.log(
      `[combinate] PNG: ${pngPath} (${(pngBuf.length / 1024).toFixed(1)} KB, ${svgW * dpr}x${svgH * dpr}px, render=${(tPng1 - tPng0).toFixed(0)}ms)`,
    );
  }
}

main().catch((e) => {
  console.error(e);
  process.exit(1);
});
