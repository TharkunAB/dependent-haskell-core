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
    records: list[tuple[str, str, str]] = []
    binding = ""
    for line in text.splitlines():
        if match := re.match(r"^  (\S+) ::", line):
            binding = match[1]
        if not line.startswith("  Totality: "):
            continue
        description = line.removeprefix("  Totality: ")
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
    for source in sources:
        rel = source.relative_to(ROOT / "src")
        counts: Counter[str] = Counter()
        for binding, verdict, detail in module_verdicts(ghc, (out / rel).with_suffix(".hi")):
            counts[verdict] += 1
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
    print(f"Per-module counts and open verdicts: {out}")


if __name__ == "__main__":
    main()
