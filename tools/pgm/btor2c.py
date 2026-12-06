"""Compile a (bitvector-only, width<=32) BTOR2 model to C for explicit-state BFS.
Emits: NS (num states), NI (num inputs), widths[], names[], init values, and
  void step(const uint32_t *s, const uint8_t *in, uint32_t *n); int bad(const uint32_t *s, const uint8_t *in);"""
import sys
lines = [l.split(';')[0].split() for l in open(sys.argv[1])]
sorts, width, expr = {}, {}, {}
states, inputs, nexts, inits, bads, cons = [], [], {}, {}, [], []
def ref(x):
    x = int(x)
    if x < 0: return f"((~{expr[-x]}) & {mask(width[-x])}u)", width[-x]
    return expr[x], width[x]
def mask(w): return (1 << w) - 1
for p in lines:
    if not p: continue
    nid, op = int(p[0]), p[1]
    if op == 'sort': sorts[nid] = int(p[3]); continue
    if op in ('init', 'next', 'bad', 'constraint'):
        if op == 'init': inits[int(p[3])] = ref(p[4])[0]
        if op == 'next': nexts[int(p[3])] = ref(p[4])[0]
        if op == 'bad': bads.append(ref(p[2])[0])
        if op == 'constraint': cons.append(ref(p[2])[0])
        continue
    w = sorts[int(p[2])]; width[nid] = w; M = f"{mask(w)}u"
    a = [ref(x)[0] for x in p[3:]] if op not in ('constd', 'state', 'input', 'slice') else None
    if op == 'state': expr[nid] = f"s[{len(states)}]"; states.append((nid, w, p[3] if len(p) > 3 else f"st{nid}")); continue
    if op == 'input': expr[nid] = f"in[{len(inputs)}]"; inputs.append((nid, w, p[3] if len(p) > 3 else f"in{nid}")); continue
    if op == 'constd': e = f"{int(p[3]) & mask(w)}u"
    elif op == 'zero': e = "0u"
    elif op == 'one': e = "1u"
    elif op == 'ones': e = M
    elif op == 'and': e = f"({a[0]} & {a[1]})"
    elif op == 'or': e = f"({a[0]} | {a[1]})"
    elif op == 'xor': e = f"({a[0]} ^ {a[1]})"
    elif op == 'not': e = f"((~{a[0]}) & {M})"
    elif op == 'add': e = f"(({a[0]} + {a[1]}) & {M})"
    elif op == 'sub': e = f"(({a[0]} - {a[1]}) & {M})"
    elif op == 'eq': e = f"(({a[0]}) == ({a[1]}))"
    elif op == 'neq': e = f"(({a[0]}) != ({a[1]}))"
    elif op == 'ulte': e = f"(({a[0]}) <= ({a[1]}))"
    elif op == 'ult': e = f"(({a[0]}) < ({a[1]}))"
    elif op == 'ite': e = f"(({a[0]}) ? ({a[1]}) : ({a[2]}))"
    elif op == 'slice':
        x, wx = ref(p[3]); hi, lo = int(p[4]), int(p[5]); e = f"((({x}) >> {lo}) & {M})"
    elif op == 'concat':
        w2 = width[abs(int(p[4]))]; e = f"((({a[0]}) << {w2}) | ({a[1]}))"
    elif op == 'srem':
        wa = width[abs(int(p[3]))]
        sx = lambda v: f"((int32_t)((uint32_t)({v}) << {32-wa}) >> {32-wa})"
        e = f"((uint32_t)(({sx(a[0])}) % ({sx(a[1])})) & {M})"
    else: raise ValueError(op)
    expr[nid] = f"t{nid}"
    # emit as local
    expr[nid] = e if len(e) < 40 else None
    if expr[nid] is None:
        expr[nid] = f"t{nid}"; lines_out = globals().setdefault('LOCALS', []); lines_out.append((nid, w, e))
L = globals().get('LOCALS', [])
o = ["#include <stdint.h>", f"#define NS {len(states)}", f"#define NI {len(inputs)}",
     "static const int widths[NS] = {" + ",".join(str(w) for _, w, _ in states) + "};",
     "static const char *names[NS] = {" + ",".join(f'"{n}"' for _, _, n in states) + "};",
     "static const char *inames[NI] = {" + ",".join(f'"{n}"' for _, _, n in inputs) + "};"]
body = [f"  uint32_t t{nid} = {e};" for nid, w, e in L]
o.append("static void step(const uint32_t *s, const uint8_t *in, uint32_t *n) {")
o += body
for k, (nid, w, nm) in enumerate(states): o.append(f"  n[{k}] = {nexts[nid]};")
o.append("}")
o.append("static int bad(const uint32_t *s, const uint8_t *in) {"); o += body
o.append("  return " + " || ".join(f"({b})" for b in bads) + ";\n}")
o.append("static void init(uint32_t *s, const uint8_t *in) {"); o += body
for k, (nid, w, nm) in enumerate(states): o.append(f"  s[{k}] = {inits.get(nid, '0u')};")
o.append("}")
print("\n".join(o))
