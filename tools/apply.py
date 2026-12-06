"""apply.py NAME PROOFFILE : re-translate NAME fresh, substitute `--sub: KEY=VALUE` macros, insert proof."""
import re, subprocess, sys, os
S = os.path.dirname(os.path.abspath(__file__))
name, pf = sys.argv[1], sys.argv[2]
rel = [l.strip() for l in open(f"{S}/list.txt") if os.path.basename(l.strip())[:-6].replace('.','_').replace('-','_') == name][0]
B = os.path.join(os.path.expanduser(os.environ.get("PATRONUS", "~/cornell/research/pdr/patronus-benchmarks")), "benchmarks/hwmcc25/bv")
out = os.path.join(S, "..", "tests/hwmcc/bv/unsolved", f"{name}.lean")
subprocess.run([os.path.expanduser(os.environ.get("BTOR2LEAN", "~/RustroverProjects/patronus/target/release/btor2lean")), f"{B}/{rel}", "-o", out], check=True)
proof = open(pf).read()
subs = []
lines = []
for l in proof.splitlines():
    if l.startswith("--sub:"):
        k, v = l[6:].strip().split("=", 1); subs.append((k, v))
    else: lines.append(l)
proof = "\n".join(lines)
for k, v in sorted(subs, key=lambda kv: -len(kv[0])):
    pre = "" if k.startswith(".") else r"(?<![\w.])"
    proof = re.sub(pre + re.escape(k) + r"(?![\w])", lambda m: v, proof)
import tempfile; tmp = tempfile.mktemp(suffix=".proof"); open(tmp, "w").write(proof)
subprocess.run([sys.executable, f"{S}/insert_proof.py", out, tmp], check=True)
