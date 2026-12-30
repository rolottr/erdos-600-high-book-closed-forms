"""Audit imported declarations in the pinned project selected by the working directory."""
from pathlib import Path
import collections
import json
import re
import subprocess

PROJECTS = {
    "camp5": {"E600": ("Erdos600.Structural", 433), "UpstreamCheck": ("Erdos600.Structural", 4)},
    "consecutive_two": {"Half": ("TrianglePacking", 8), "Extraction": ("Erdos600", 8)},
}
modules = PROJECTS[Path.cwd().name]
manifest = json.loads(Path("lake-manifest.json").read_text())
for package in manifest["packages"]:
    path = Path(manifest["packagesDir"]) / package["name"]
    rev = subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()
    if rev != package["rev"]:
        raise SystemExit(f"Dependency revision mismatch in {path}")

required = {}
for module, (namespace, count) in modules.items():
    source = Path(module + ".lean").read_text()
    if re.search(r"\b(sorry|admit|native_decide|axiom)\b", source):
        raise SystemExit(f"Disallowed declaration or tactic in {module}")
    names = re.findall(r"^(?:@\[simp\] |private )?(?:theorem|lemma) (\S+)", source, re.M)
    if len(set(names)) != count:
        raise SystemExit(f"Expected {count} named results in {module}, got {len(set(names))}")
    required[module] = {f"{namespace}.{name}" for name in names}

# Inspect the actual imported constants, including private and generated theorems.
imports = "".join(f"import {m}\n" for m in modules)
targets = ", ".join("`" + m for m in modules)
audit = """
import Lean
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let targets : List Name := [TARGETS]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod ∈ targets then
      for c in data.constants do
        if let .thmInfo thm := c then
          let axioms ← collectAxioms thm.name
          for ax in axioms do
            unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
              throwError "Unexpected axiom {ax} in {thm.name}"
          IO.println s!"AUDIT {mod} {privateToUserName thm.name} {axioms}"
""".replace("TARGETS", targets)
result = subprocess.run(["lake", "env", "lean", "--stdin"], input=imports + audit,
                        text=True, stdout=subprocess.PIPE)
counts = collections.Counter()
for line in result.stdout.splitlines():
    if not line.startswith("AUDIT "):
        print(line)
        continue
    _, module, name, axioms = line.split(" ", 3)
    if name in required[module]:
        required[module].remove(name)
        counts[module, axioms] += 1
        print(line)
result.check_returncode()
for module, missing in required.items():
    if missing:
        raise SystemExit(f"Missing from {module}: {sorted(missing)}")
for (module, axioms), count in sorted(counts.items()):
    print(f"{module}: {count} named results with axioms {axioms}")
