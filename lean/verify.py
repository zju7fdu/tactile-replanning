"""Run with Python 3 and Lean 4.19.0. No network access is required."""
from pathlib import Path
import hashlib
import os
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
env = {k: v for k, v in os.environ.items() if k not in ("LEAN_PATH", "LEAN_SRC_PATH")}

def run_lean(*args):
    result = subprocess.run(["lean", *args], cwd=root, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        sys.exit(result.stdout or "Lean did not finish successfully")
    return result.stdout.strip()

version = run_lean("--version")
if not re.search(r"version 4\.19\.0(?:,|\))", version):
    sys.exit("Use Lean 4.19.0 for this reproduction. Found " + version)
print(version)
files = {"TactileLimits.lean": 26, "Threshold.lean": 17, "Intervals.lean": 8}
for filename, expected in files.items():
    source = root / filename
    text = source.read_text(encoding="utf-8")
    if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b",text):
        sys.exit("Unexpected declaration, placeholder, or native tactic")
    theorems = re.findall(r"^theorem (\w+)", text, re.M)
    audits = re.findall(r"^#print axioms ([.\w]+)$", text, re.M)
    if len(theorems) != expected or [x.split(".")[-1] for x in audits] != theorems:
        sys.exit("Audit list is incomplete")
    out = run_lean("-DwarningAsError=true", source.name)
    flat = " ".join(out.split())
    reports = re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", flat)
    if [name for name,_ in reports] != audits:
        sys.exit("Unexpected dependency output\n"+out)
    deps = {dep.strip() for _,graph in reports for dep in graph.split(",") if dep.strip()}
    if deps - {"Classical.choice", "propext", "Quot.sound"}:
        sys.exit("Unexpected axioms " + str(deps))
    print("Source SHA-256", hashlib.sha256(source.read_bytes()).hexdigest())
    print("Command   lean -DwarningAsError=true", source.name)
    print("Lean exit code   0")
    print(out)
    print("PASS  ", expected, "theorems checked and audited")
print("Total theorem declarations checked and audited", sum(files.values()))
