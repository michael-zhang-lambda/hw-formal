"""Random simulator over the lean2smt model. Collects reachable states (respecting constraint)."""
import os as _os, sys as _sys
_TOOLS = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..')
_BENCH = _os.path.join(_TOOLS, '..', 'tests', 'hwmcc', 'bv', 'unsolved')
import sys, re, random, pickle
sys.path.insert(0, _TOOLS)
from lean2smt import Model
MODEL = _os.path.join(_BENCH, 'xepic_a12.lean')
def parse(s):
    toks = re.findall(r'\(|\)|[^\s()]+', s); pos = [0]
    def go():
        t = toks[pos[0]]; pos[0] += 1
        if t != '(': return t
        out = []
        while toks[pos[0]] != ')': out.append(go())
        pos[0] += 1; return out
    return go()
def compile_(e, W):
    """returns python expression string; W: name->width for atoms. values are ints, bools as 0/1."""
    if isinstance(e, str):
        if e.startswith('#b'): return str(int(e[2:], 2)), len(e) - 2
        if e.startswith('#x'): return str(int(e[2:], 16)), 4 * (len(e) - 2)
        if e == 'true': return '1', 0
        if e == 'false': return '0', 0
        return f"V['{e}']", W[e]
    h = e[0]
    if h == '_': return str(int(e[1][2:])), int(e[2])
    if isinstance(h, list):  # indexed op
        op = h[1]
        if op == 'extract':
            hi, lo = int(h[2]), int(h[3]); x, _ = compile_(e[1], W); return f"(({x})>>{lo}&{(1<<(hi-lo+1))-1})", hi - lo + 1
        if op == 'zero_extend':
            x, w = compile_(e[1], W); return x, w + int(h[2])
        if op == 'sign_extend':
            x, w = compile_(e[1], W); k = int(h[2]); return f"sx({x},{w},{k})", w + k
        if op.startswith('bv'): return str(int(op[2:])), int(h[2])
        raise ValueError(h)
    args = [compile_(a, W) for a in e[1:]]; xs = [a[0] for a in args]; w = args[0][1] if args else 0
    M = (1 << w) - 1
    if h == 'bvand': return '(' + '&'.join(xs) + ')', w
    if h == 'bvor': return '(' + '|'.join(xs) + ')', w
    if h == 'bvxor': return '(' + '^'.join(xs) + ')', w
    if h == 'bvnot': return f"({xs[0]}^{M})", w
    if h == 'bvneg': return f"((-{xs[0]})&{M})", w
    if h == 'bvadd': return f"(({'+'.join(xs)})&{M})", w
    if h == 'bvsub': return f"(({xs[0]}-{xs[1]})&{M})", w
    if h == 'bvmul': return f"(({xs[0]}*{xs[1]})&{M})", w
    if h == 'concat': return f"(({xs[0]})<<{args[1][1]}|({xs[1]}))", args[0][1] + args[1][1]
    if h == 'ite': return f"(({xs[1]}) if ({xs[0]}) else ({xs[2]}))", args[1][1]
    if h == '=': return f"int(({xs[0]})==({xs[1]}))", 0
    if h == 'not': return f"(1-({xs[0]}))", 0
    if h == 'and': return '(' + ' and '.join(f"({x})" for x in xs) + ' and 1)' if xs else '1', 0
    if h == 'or': return 'int(' + ' or '.join(f"({x})" for x in xs) + ')' if xs else '0', 0
    if h == '=>': return f"int((not ({xs[0]})) or ({xs[1]}))", 0
    if h == 'bvult': return f"int(({xs[0]})<({xs[1]}))", 0
    if h == 'bvule': return f"int(({xs[0]})<=({xs[1]}))", 0
    if h == 'bvugt': return f"int(({xs[0]})>({xs[1]}))", 0
    if h == 'bvuge': return f"int(({xs[0]})>=({xs[1]}))", 0
    if h == 'bvslt': return f"int(sg({xs[0]},{w})<sg({xs[1]},{w}))", 0
    if h == 'bvsle': return f"int(sg({xs[0]},{w})<=sg({xs[1]},{w}))", 0
    if h == 'bvshl': return f"(({xs[0]})<<({xs[1]})&{M})", w
    if h == 'bvlshr': return f"(({xs[0]})>>({xs[1]}))", w
    raise ValueError(h)
def sg(x, w): return x - (1 << w) if x >> (w - 1) else x
def sx(x, w, k): return x | (((1 << k) - 1) << w) if x >> (w - 1) else x
class Sim:
    def __init__(s):
        m = s.m = Model(MODEL)
        W = {}
        for k, (n, w) in enumerate(m.states): W[f's_{k}'] = w; W[f'o_{k}'] = w
        for k, (n, w) in enumerate(m.inputs): W[f'i_{k}'] = w
        code = ["def step(V):"]
        for tag, (fn, w, b) in m.decls:
            if not fn.startswith('s_t'): continue
            W[fn] = w; code.append(f"  V['{fn}']={compile_(parse(b), W)[0]}")
        code.append("  return [" + ",".join(compile_(parse(m.next[n]), W)[0] for n, _ in m.states) + "]")
        pd = [(fn, w, b) for tag, (fn, w, b) in m.decls if fn.startswith('p')]
        code.append("def cons(V):")
        for fn, w, b in pd: W[fn] = w; code.append(f"  V['{fn}']={compile_(parse(b), W)[0]}")
        code.append(f"  return {compile_(parse(m.constraint), W)[0]}")
        code.append("def bad(V):")
        for fn, w, b in pd: code.append(f"  V['{fn}']={compile_(parse(b), W)[0]}")
        code.append(f"  return {compile_(parse(m.bad), W)[0]}")
        code.append("def init(V):")
        oi = [(fn, w, b) for tag, (fn, w, b) in m.decls if fn.startswith('o_t')]
        for fn, w, b in oi: W[fn] = w; code.append(f"  V['{fn}']={compile_(parse(b), W)[0]}")
        code.append("  return [" + ",".join(compile_(parse(m.init[n]), W)[0] for n, _ in m.states) + "]")
        g = {'sg': sg, 'sx': sx, 'int': int}; exec("\n".join(code), g)
        s.step, s.cons, s.bad, s.init = g['step'], g['cons'], g['bad'], g['init']
        s.SW = [w for _, w in m.states]; s.IW = [w for _, w in m.inputs]
    def env(s, st, inp):
        V = {f's_{k}': v for k, v in enumerate(st)}
        V.update({f'i_{k}': v for k, v in enumerate(inp)}); return V
