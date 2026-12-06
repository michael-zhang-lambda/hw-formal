"""Emit the Lean proof for pgm_protocol_8_prop6 from DSL candidates (decoded names, XOR shown explicitly)."""
import pickle, sys
from dsl import *
cs = pickle.load(open(sys.argv[1], 'rb')); keep = [l.strip() for l in open(sys.argv[2]) if l.strip()]
by = {smt(c): c for c in cs}
inv = [by[k] for k in keep]
def le_(e):
    t = e[0]
    if t == 'v':
        n = e[1]; s = f"s.«{n}»"
        if WID[n] == 1: s = f"(BitVec.zeroExtend 8 {s})"
        elif WID[n] == 16: s = f"(BitVec.extractLsb 7 0 {s})"
        return f"({s} ^^^ {XOR[n]}#8)" if XOR[n] else s
    if t == 'c': return f"{e[1] % 256}#8"
    if t == '+': return f"({le_(e[1])} + {le_(e[2])})"
    if t == 'ite': return f"(if {lp(e[1])} then {le_(e[2])} else {le_(e[3])})"
def lp(p):
    t = p[0]
    if t == 'true': return "True"
    if t == 'le': return f"({le_(p[1])} ≤ {le_(p[2])})"
    if t == 'eq': return f"({le_(p[1])} = {le_(p[2])})"
    if t == 'and': return "(" + " ∧ ".join(lp(x) for x in p[1:]) + ")" if len(p) > 1 else "True"
    if t == 'or': return "(" + " ∨ ".join(lp(x) for x in p[1:]) + ")" if len(p) > 1 else "False"
    if t == 'not': return f"(¬ {lp(p[1])})"
    if t == 'imp': return f"({lp(p[1])} → {lp(p[2])})"
assert all(p[0]=="imp" and p[1]==VALID for p in inv)
body = "\n  ∧ ".join(lp(p[2]) for p in inv)
print(f"""
/-! Inductive invariant, derived from the protocol (see METHODS.md §3.6).
Variables are stored XOR their initial value (BEEM encoding), so `s.v ^^^ k` is the DVE value;
the initial control location of a process is encoded by its bit being 0.
Core argument:
* lag: RXW_LEAD is at least the last delivered SPM; the latest SPM carries TXW_LEAD - c and an SPM
  is in flight at most 6 ticks, during which TXW_LEAD advances at most once (it needs x ≥ 5);
  hence TXW_LEAD - RXW_LEAD ≤ 4.
* NAKs enter RN as RXW_LEAD+1 (then RXW_LEAD increments), so RN holds strictly increasing values
  ≤ RXW_LEAD, each ≥ TXW_LEAD - 4; so RN never holds more than 5 entries (< 7). -/
def Inv (s : State) : Prop :=
  s.«dve_invalid» = 0#1 →
  ({body})
""")
