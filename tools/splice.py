"""Splice the proof part of a proved file into a freshly generated translation.
usage: splice.py PROVED.lean NEW.lean OUT.lean
The proof part is everything between the closing `}` of `<N>_sys` and `end <N>`,
plus `set_option` lines right after `namespace` and the BVDecide import."""
import re, sys
def parts(src):
    name = re.search(r"^namespace (\S+)", src, re.M).group(1)
    start = src.index(f"def {name}_sys : TransSys")
    close = src.index("\n}\n", start) + 3
    end = src.rindex(f"end {name}")
    return name, close, end
old, new = open(sys.argv[1]).read(), open(sys.argv[2]).read()
n1, c1, e1 = parts(old); n2, c2, e2 = parts(new)
assert n1 == n2, (n1, n2)
proof = old[c1:e1]
out = new[:c2] + proof + new[e2:]
opts = re.findall(r"^set_option .*$", old[:old.index("structure")], re.M)
if opts:
    out = out.replace(f"namespace {n2}\n", f"namespace {n2}\n\n" + "\n".join(opts) + "\n", 1)
if "import Std.Tactic.BVDecide" in old and "import Std.Tactic.BVDecide" not in out:
    out = out.replace("import HwFormal.BVArray\n", "import HwFormal.BVArray\nimport Std.Tactic.BVDecide\n", 1)
open(sys.argv[3], "w").write(out)
