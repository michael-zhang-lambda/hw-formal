"""Tiny DSL for pgm candidates: each expression -> SMT text over S(k) (stored, XOR-encoded) and a
Python evaluator over decoded values. Values are 8-bit; all arithmetic is small (no wrap)."""
import os as _os, sys as _sys
_TOOLS = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..')
_BENCH = _os.path.join(_TOOLS, '..', 'tests', 'hwmcc', 'bv', 'unsolved')
import sys
sys.path.insert(0, _os.path.join(_TOOLS, 'pgm')); sys.path.insert(0, _TOOLS)
from lean2smt import Model
import re
m = Model(_os.path.join(_BENCH, 'pgm_protocol_8_prop6_func_interl.lean'))
NAMES = [n.strip('«»') for n, _ in m.states]; IDX = {n: k for k, n in enumerate(NAMES)}
WID = {n: w for n, (_, w) in zip(NAMES, m.states)}
XOR = {}
for n, _ in m.states:
    mm = re.match(r"\(bvxor \(_ bv(\d+) \d+\)", m.next[n]); XOR[n.strip('«»')] = int(mm.group(1)) if mm else 0
# expressions: ('v',name) ('c',int) ('+',a,b) ; props: ('le',a,b) ('eq',a,b) ('and',..) ('or',..) ('not',p) ('imp',p,q) ('true',)
def V(n): return ('v', n)
def C(k): return ('c', k)
def add(a, b): return ('+', a, b)
def ITE(p, a, b): return ('ite', p, a, b)
def le(a, b): return ('le', a, b)
def lt(a, b): return ('not', ('le', b, a))
def eq(a, b): return ('eq', a, b)
def AND(*ps): return ('and',) + tuple(ps)
def OR(*ps): return ('or',) + tuple(ps)
def NOT(p): return ('not', p)
def IMP(p, q): return ('imp', p, q)
def smt_e(e):
    t = e[0]
    if t == 'v':
        n = e[1]; s = f"S({IDX[n]})"
        if WID[n] == 1: s = f"((_ zero_extend 7) {s})"
        elif WID[n] == 16: s = f"((_ extract 7 0) {s})"
        return f"(bvxor {s} (_ bv{XOR[n]} 8))" if XOR[n] else s
    if t == 'c': return f"(_ bv{e[1] % 256} 8)"
    if t == '+': return f"(bvadd {smt_e(e[1])} {smt_e(e[2])})"
    if t == 'ite': return f"(ite {smt(e[1])} {smt_e(e[2])} {smt_e(e[3])})"
def smt(p):
    t = p[0]
    if t == 'true': return "true"
    if t == 'le': return f"(bvule {smt_e(p[1])} {smt_e(p[2])})"
    if t == 'eq': return f"(= {smt_e(p[1])} {smt_e(p[2])})"
    if t == 'and': return "(and " + " ".join(smt(x) for x in p[1:]) + " true)"
    if t == 'or': return "(or " + " ".join(smt(x) for x in p[1:]) + " false)"
    if t == 'not': return f"(not {smt(p[1])})"
    if t == 'imp': return f"(=> {smt(p[1])} {smt(p[2])})"
def ev_e(e, s):
    t = e[0]
    if t == 'v': return s[e[1]]
    if t == 'c': return e[1] % 256
    if t == '+': return (ev_e(e[1], s) + ev_e(e[2], s)) % 256
    if t == 'ite': return ev_e(e[2], s) if ev(e[1], s) else ev_e(e[3], s)
def ev(p, s):
    t = p[0]
    if t == 'true': return True
    if t == 'le': return ev_e(p[1], s) <= ev_e(p[2], s)
    if t == 'eq': return ev_e(p[1], s) == ev_e(p[2], s)
    if t == 'and': return all(ev(x, s) for x in p[1:])
    if t == 'or': return any(ev(x, s) for x in p[1:])
    if t == 'not': return not ev(p[1], s)
    if t == 'imp': return (not ev(p[1], s)) or ev(p[2], s)
# process locations (initial location bit is inverted)
PROC = {'sender': ('a_s0', ['s1', 's0_1', 's0_2', 's0_3', 's0_4', 's0_5', 's0_6', 's1_1', 's1_2']),
        'element': ('a_e0', ['e0_1', 'e0_2', 'e1', 'e_odata', 'e_odata1', 'e_odata2', 'e_rdata', 'e_rdata1', 'e_rdata2', 'e_nak', 'e_spm', 'e_spm1', 'e_spm2']),
        'receiver': ('a_r0', ['r1', 'r0_1', 'r0_2', 'r2', 'r3', 'r4', 'r_trail', 'r_out', 'r_tmp'])}
for X in ('SN', 'NR'): PROC[X] = (f'a_q_{X}', ['in_1', 'out_1', 'in_2', 'out_2', 'in_3', 'out_3'])
for X in ('NS', 'RN'): PROC[X] = (f'a_q_{X}', ['in_1', 'out_1'])
INITLOC = {'sender': 's0', 'element': 'e0', 'receiver': 'r0', 'SN': 'q', 'NR': 'q', 'NS': 'q', 'RN': 'q'}
def at(proc, loc):
    base, others = PROC[proc]
    if loc == INITLOC[proc]: return eq(V(base), C(0))
    bit = f"a_{loc}" if proc in ('sender', 'element', 'receiver') else f"a_q_{loc}_{proc}"
    return AND(eq(V(base), C(1)), eq(V(bit), C(1)))
VALID = eq(V('dve_invalid'), C(0))
