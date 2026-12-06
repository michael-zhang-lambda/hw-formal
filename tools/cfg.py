"""Print the transition disjuncts of a SV-COMP-style `valid` update, with names abbreviated."""
import re, sys
src = open(sys.argv[1]).read()
abbr = [(r"«!\{\$\(in_main#0\)<\$\(in_runTest#4\)<\$\(in_test#1\)<\$\(in___VERIFIER_nondet_int#(\d)\)<h#<__VERIFIER_nondet_int.return>>>>>\}»", r"nd\1"),
        (r"«!\{\$\(in_main#0\)<\$\(in_runTest#4\)<\$\(in_test#1\)<\$\(in_cleanup#8\)<i>>>>\}(\.next)?»", r"ci\1"),
        (r"«%\{\$\(in_main#0\)<\$\(in_runTest#4\)<\$\(in_test#1\)<\$\(in_cleanup#8\)<i>>>>\}#1»", "ci_tmp"),
        (r"«!\{\$\(in_main#0\)<\$\(in_runTest#4\)<\$\(in_test#1\)<splverifierCounter>>>\}(\.next)?»", r"cnt\1"),
        (r"«!\{(\w+)\}(\.next)?»", r"\1\2"), (r"«!pc\[(\d)\](\.next)?»", r"pc\1\2"), (r"«(\w+)»", r"\1"),
        (r"BitVec\.ofBool", "B"), (r"4294967295#32", "-1"), (r"#32", ""), (r"#1\b", "")]
for a, b in abbr: src = re.sub(a, b, src)
open(sys.argv[2], "w").write(src)
