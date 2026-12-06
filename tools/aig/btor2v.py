"""BTOR2 (bit-vector only) -> synthesizable Verilog for yosys (`write_aiger -zinit`).
States are registers `s<nid>`; states without init are left uninitialized; constraints become
`assume`, the (single) bad becomes `assert(!bad)`."""
import sys
L = [l.split(';')[0].split() for l in open(sys.argv[1])]
W, E = {}, {}
decl, assigns, regs = [], [], []
inputs, cons, bads, inits, nexts = [], [], [], {}, {}
def r(x):
    x = int(x)
    return (f"(~{E[-x]})" if x < 0 else E[x])
BIN = dict(add='+', sub='-', mul='*', udiv='/', urem='%', sll='<<', srl='>>', xor='^', **{'and': '&', 'or': '|'})
CMP = dict(eq='==', neq='!=', ult='<', ulte='<=', ugt='>', ugte='>=')
SCMP = dict(slt='<', slte='<=', sgt='>', sgte='>=')
for p in L:
    if not p: continue
    nid, op = int(p[0]), p[1]
    if op == 'sort':
        if p[2] != 'bitvec': raise SystemExit("arrays unsupported")
        W[nid] = int(p[3]); continue
    def wire(expr, w):
        W[nid] = w; E[nid] = f"w{nid}"; decl.append(f"  wire [{w-1}:0] w{nid};"); assigns.append(f"  assign w{nid} = {expr};")
    if op == 'input':
        w = W[int(p[2])]; W[nid] = w; E[nid] = f"in{nid}"; inputs.append((nid, w))
    elif op == 'state':
        w = W[int(p[2])]; W[nid] = w; E[nid] = f"s{nid}"; regs.append((nid, w))
    elif op == 'init': inits[int(p[3])] = p[4]
    elif op == 'next': nexts[int(p[3])] = p[4]
    elif op in ('const', 'constd', 'consth', 'zero', 'one', 'ones'):
        w = W[int(p[2])]
        v = {'const': lambda: int(p[3], 2), 'constd': lambda: int(p[3]) % (1 << w), 'consth': lambda: int(p[3], 16),
             'zero': lambda: 0, 'one': lambda: 1, 'ones': lambda: (1 << w) - 1}[op]()
        wire(f"{w}'d{v}", w)
    elif op == 'not': wire(f"~{r(p[3])}", W[int(p[2])])
    elif op == 'neg': wire(f"-{r(p[3])}", W[int(p[2])])
    elif op in BIN: wire(f"{r(p[3])} {BIN[op]} {r(p[4])}", W[int(p[2])])
    elif op == 'sra': wire(f"$signed({r(p[3])}) >>> {r(p[4])}", W[int(p[2])])
    elif op in ('nand', 'nor', 'xnor'):
        o = {'nand': '&', 'nor': '|', 'xnor': '^'}[op]; wire(f"~({r(p[3])} {o} {r(p[4])})", W[int(p[2])])
    elif op in CMP: wire(f"({r(p[3])} {CMP[op]} {r(p[4])})", 1)
    elif op in SCMP: wire(f"($signed({r(p[3])}) {SCMP[op]} $signed({r(p[4])}))", 1)
    elif op == 'implies': wire(f"(~{r(p[3])} | {r(p[4])})", 1)
    elif op == 'iff': wire(f"({r(p[3])} == {r(p[4])})", 1)
    elif op == 'ite': wire(f"({r(p[3])} ? {r(p[4])} : {r(p[5])})", W[int(p[2])])
    elif op == 'concat': wire(f"{{{r(p[3])}, {r(p[4])}}}", W[int(p[2])])
    elif op == 'slice': wire(f"{r(p[3])}[{p[4]}:{p[5]}]", W[int(p[2])])
    elif op == 'uext':
        w = W[int(p[2])]; k = int(p[4]); wire(f"{{{k}'d0, {r(p[3])}}}" if k else r(p[3]), w)
    elif op == 'sext':
        w = W[int(p[2])]; k = int(p[4]); a = r(p[3]); aw = w - k
        wire(f"{{{{{k}{{{a}[{aw-1}]}}}}, {a}}}" if k else a, w)
    elif op in ('redor', 'redand', 'redxor'): wire(f"{ {'redor':'|','redand':'&','redxor':'^'}[op]}{r(p[3])}", 1)
    elif op == 'inc': wire(f"{r(p[3])} + 1", W[int(p[2])])
    elif op == 'dec': wire(f"{r(p[3])} - 1", W[int(p[2])])
    elif op == 'constraint': cons.append(r(p[2]))
    elif op == 'bad': bads.append(r(p[2]))
    elif op in ('output', 'fair', 'justice'): pass
    else: raise SystemExit(f"unsupported op {op}")
# note: `~` on a negative ref inside r() is fine because widths match
out = ["module top(input clk" + "".join(f", input [{w-1}:0] in{n}" for n, w in inputs) + ");"]
for n, w in regs:
    out.append(f"  reg [{w-1}:0] s{n};")
out += decl + assigns
for n, w in regs:
    if n in inits: out.append(f"  initial s{n} = {E[int(inits[n])]};" if False else "")
# initial values must be constants for yosys: resolve init exprs that are constant wires
consts = {}
for p in L:
    if p and p[1] in ('const', 'constd', 'consth', 'zero', 'one', 'ones'):
        consts[int(p[0])] = None
init_lines = []
for p in L:
    if p and p[1] == 'init':
        sid, vid = int(p[3]), int(p[4])
        # find literal text in assigns
        txt = [a for a in assigns if a.startswith(f"  assign w{vid} = ")]
        if not txt: raise SystemExit(f"non-constant init for {sid}")
        init_lines.append(f"  initial s{sid} = {txt[0].split(' = ',1)[1][:-1]};")
out += init_lines
out.append("  always @(posedge clk) begin")
for n, w in regs:
    out.append(f"    s{n} <= {r(nexts[n])};") if n in nexts else sys.exit(f"state {n} has no next (unsupported)")
out.append("  end")
for c in cons: out.append(f"  always @* assume({c});")
for b in bads: out.append(f"  always @* assert(!{b});")
out.append("endmodule")
print("\n".join(l for l in out if l != ""))
