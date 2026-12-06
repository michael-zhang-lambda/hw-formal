"""Replace the generated `sorry` theorems with a proof block ({N} = system name;
lines starting with `--header:` go right after `namespace`)."""
import re, sys
lean, proof = sys.argv[1], open(sys.argv[2]).read()
src = open(lean).read()
name = re.search(r"^namespace (\S+)", src, re.M).group(1)
proof = proof.replace("{N}", name)
hdr = [l[len("--header:"):] for l in proof.splitlines() if l.startswith("--header:")]
proof = "\n".join(l for l in proof.splitlines() if not l.startswith("--header:")).strip("\n")
start = src.index(f"theorem {name}_safe"); end_ = src.index(f"end {name}")
src = src[:start] + proof + "\n\n" + src[end_:]
if "import Std.Tactic.BVDecide" not in src:
    src = src.replace("import HwFormal.BVArray\n", "import HwFormal.BVArray\nimport Std.Tactic.BVDecide\n", 1)
if hdr:
    src = src.replace(f"namespace {name}\n", f"namespace {name}\n\n" + "\n".join(hdr) + "\n", 1)
open(lean, "w").write(src)
