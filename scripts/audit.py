#!/usr/bin/env python3
"""Check the default import graph, transitive axiom dependencies and COVERAGE.md.

Run after lake build. The Lean command reads module data, not a list of theorem
names obtained by searching the source. It lives on stdin, outside the proof tree.
"""
import argparse
from collections import Counter
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
# A deliberately conservative extra guard, including comments and strings.
FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|sorryAx|axioms?|native_decide|bv_decide|ofReduceBool|"
    r"ofReduceNat|implemented_by|extern|unsafe|trustCompiler|run_tac|run_cmd)\b"
)
AUDIT = r"""
import WordLattice
import Lean
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for mod in env.header.modules, md in env.header.moduleData do
    if (`WordLattice).isPrefixOf mod.module then
      unless mod.importAll do
        throwError "cannot inspect private declarations in {mod.module}"
      IO.println s!"MODULE\t{mod.module}"
      -- Iterate by defining module, never by declaration namespace or visibility.
      for c in md.constants do
        if let .axiomInfo _ := c then
          throwError "project axiom {c.name}"
        let axs ← Lean.collectAxioms c.name
        for a in axs do
          unless allowed.contains a do
            throwError "{mod.module}: {c.name} depends on forbidden axiom {a}"
        if let .thmInfo _ := c then
          let deps := String.intercalate "," (axs.toList.map Name.toString)
          IO.println s!"THEOREM\t{mod.module}\t{c.name}\t{deps}"
"""


def sources():
    modules = set()
    for directory, subdirs, files in os.walk(ROOT):
        if Path(directory) == ROOT:
            subdirs[:] = [d for d in subdirs if d not in {".lake", ".git"}]
        for file in files:
            if not file.endswith(".lean"):
                continue
            path = Path(directory) / file
            rel = path.relative_to(ROOT)
            name = ".".join(rel.with_suffix("").parts)
            if name in modules or not (name == "WordLattice" or name.startswith("WordLattice.")):
                sys.exit(f"unexpected module path {rel}")
            modules.add(name)
            for i, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
                if match := FORBIDDEN.search(line):
                    sys.exit(f"{rel}:{i}: disallowed token {match.group()}")
    if "WordLattice" not in modules:
        sys.exit("missing WordLattice.lean")
    return modules


def check(modules, coverage, verbose):
    result = subprocess.run(
        ["lake", "env", "lean", "--stdin"], cwd=ROOT, input=AUDIT,
        text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    if result.returncode:
        sys.exit(result.stdout or f"Lean audit exited {result.returncode}")
    imported = set()
    counts = Counter()
    theorems = set()
    dependencies = set()
    for line in result.stdout.splitlines():
        if line.startswith("MODULE\t"):
            imported.add(line.split("\t")[1])
        elif line.startswith("THEOREM\t"):
            _, module, name, deps = line.split("\t")
            counts[module] += 1
            theorems.add(name)
            dependencies.update(filter(None, deps.split(",")))
            if verbose:
                print(line)
        else:
            print(line)
    if imported != modules:
        sys.exit(f"missing imports {sorted(modules-imported)}, stale modules {sorted(imported-modules)}")
    if not theorems:
        sys.exit("no project theorems found")
    claims = set(re.findall(r"`(WordLattice\.[^`\n]+)`", coverage))
    if not claims:
        sys.exit("no fully qualified theorem names found in COVERAGE.md")
    if missing := claims - theorems:
        sys.exit(f"COVERAGE.md names missing theorems: {sorted(missing)}")
    for module in sorted(imported):
        print(f"{module}: {counts[module]} theorems")
    print(f"PASS: {len(imported)} modules, {sum(counts.values())} theorem declarations "
          f"(including private and auxiliary), {len(claims)} named in COVERAGE.md")
    print("Theorem axiom dependencies:", ", ".join(sorted(dependencies)) or "none")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verbose", action="store_true", help="print each theorem and its axioms")
    args = parser.parse_args()
    check(sources(), (ROOT / "COVERAGE.md").read_text(encoding="utf-8"), args.verbose)
