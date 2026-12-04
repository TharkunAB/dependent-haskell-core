#!/usr/bin/env python3
"""Build the kernels with totality metadata and report every standalone verdict."""

from collections import Counter
from collections.abc import Iterable, Sequence
import csv
import os
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parents[1]
VERDICTS = (
    "total assuming TERMINATING",
    "total via TERMINATING",
    "not total",
    "unknown",
    "total",
    "dfun",
    "default",
)


def module_verdicts(ghc: str, iface: Path) -> list[tuple[str, str, str]]:
    """Read each declaration's verdict and retain its diagnostic."""
    text = subprocess.check_output([ghc, "--show-iface", iface], text=True)
    return read_verdicts(iface, text)


def read_verdicts(iface: Path, text: str) -> list[tuple[str, str, str]]:
    """Each printed value declaration needs its own verdict."""
    records: list[tuple[str, str, str]] = []
    for declaration in re.split(r"^[0-9a-f]{32}\n", text, flags=re.MULTILINE)[1:]:
        signature = re.match(r"  (\S+) ::", declaration)
        status = re.search(r"^  Totality: (.+)$", declaration, re.MULTILINE)
        if signature is None:
            if status is not None:
                raise ValueError(f"{iface}: totality verdict without a value declaration")
            continue
        binding = signature[1]
        if status is None:
            raise ValueError(f"{iface}: missing totality verdict for {binding}")
        description = status[1]
        for verdict in VERDICTS:
            if description == verdict or description.startswith(verdict + " "):
                records.append((binding, verdict, description))
                break
        else:
            raise ValueError(f"{iface}: unrecognized totality verdict {description!r}")
    return records


def write_table(path: Path, header: tuple[str, ...], rows: Iterable[Sequence[str | int]]) -> None:
    with path.open("w", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(header)
        writer.writerows(rows)


def main() -> None:
    sources = sorted((ROOT / "src" / "DHCore").rglob("*.hs"))
    env = os.environ.copy()
    # The sibling source interfaces must carry the same totality metadata.
    env.pop("DHCORE_PACKAGE_DB", None)
    root = Path(env.get("DHCORE_BUILD_DIR", ROOT / "_build")).resolve()
    env["DHCORE_BUILD_DIR"] = str(root)
    out = root / "totality"
    out.mkdir(parents=True, exist_ok=True)
    subprocess.run(
        [ROOT / "scripts" / "ghc.sh", "totality", "--make", "-O0", "-fno-code",
         "-fwrite-interface", "-fwrite-totality", *sources],
        cwd=ROOT, env=env, check=True,
    )
    ghc = env.get("DHCORE_GHC", "ghc")
    modules: list[tuple[str, int, int, int, int, int]] = []
    exceptions: list[tuple[str, str, str, str]] = []
    totals: Counter[str] = Counter()
    source_names: Counter[str] = Counter()
    for source in sources:
        rel = source.relative_to(ROOT / "src")
        counts: Counter[str] = Counter()
        for binding, verdict, detail in module_verdicts(ghc, (out / rel).with_suffix(".hi")):
            counts[verdict] += 1
            if not binding.startswith("$") and verdict not in {"dfun", "default"}:
                source_names[verdict] += 1
            if verdict not in {"total", "dfun", "default"}:
                exceptions.append((str(rel), binding, verdict, detail))
        totals.update(counts)
        modules.append((str(rel), counts["total"], counts["unknown"], counts["not total"],
                        counts["total assuming TERMINATING"] + counts["total via TERMINATING"],
                        counts["dfun"] + counts["default"]))
    write_table(out / "modules.tsv", ("module", "total", "unknown", "partial", "assumed", "dictionary"), modules)
    write_table(out / "open.tsv", ("module", "binding", "verdict", "reason"), exceptions)
    dictionaries = totals["dfun"] + totals["default"]
    standalone = sum(totals.values()) - dictionaries
    if not standalone:
        raise ValueError("the compiler emitted no standalone totality verdicts")
    assumed = totals["total assuming TERMINATING"] + totals["total via TERMINATING"]
    print(f"{len(sources)} kernel modules: {totals['total']}/{standalone} total "
          f"({100 * totals['total'] / standalone:.2f}%), {totals['unknown']} unknown, "
          f"{totals['not total']} partial, {assumed} assumed. {dictionaries} dictionary entries.")
    print(f"Bindings with source names: {source_names['total']}/{sum(source_names.values())} total.")
    print(f"Per-module counts and open verdicts: {out}")


if __name__ == "__main__":
    main()
