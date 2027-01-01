#!/usr/bin/env python3 -I
# SPDX-License-Identifier: CC-BY-4.0
"""leafsplit_gen.py OUT.lean : LEAF_SPLIT MEASUREMENT ONLY.  Writes the scratch module RHE.UNS_MEAS: copies of the RH walker (RH0.lean: walkRH/loopRH/runChunkRH/runChunkRHB)
with the facet loop (leafRAux) and/or the lemma Farkas check (fkQ inside lemR) short-circuited, plus `UNSOUND_chunk_closedRV_<V>` theorems proved by `sorry`.
Variants: F = facet loop short-circuited, L = lemma check short-circuited, W = both.  These are UNSOUND on purpose (kernel-time measurement of the share of the two
checks); the module, its theorems and everything built from it must never be cited, stored as evidence or reach a ledger.  Generated text is never committed."""
import re, sys
SRC = 'LRSpectrumFull/Delta5/N7/M1/RH/RH0.lean'
t = open(SRC, encoding='utf-8').read()
a = t.index('mutual\ndef walkRH'); b = t.index('\nend\n', a) + 5
core = t[a:b]
assert 'leafRAux p K FT cm nfs 0' in core and 'lemR p T K Hl' in core, 'RH0 layout changed'
out = ['import Mathlib', 'import LRSpectrumFull.Delta5.N7.M1.RH.RH2', 'import LRSpectrumFull.Delta5.N7.WLeafRV12', '',
       '/-! UNSOUND MEASUREMENT MODULE (LEAF_SPLIT): short-circuited copies of the St7R chunk checker.  NOT a proof of anything.  Never cite, never keep as evidence. -/',
       'set_option linter.all false', 'namespace Delta5.N7acc.M1.UNS', 'open Delta5.N7acc Delta5.N7acc.Q Delta5.N7acc.M1', '',
       '/-- facet loop short-circuited (UNSOUND) -/',
       'def leafRAuxU_F (p : Par) (K FT cm : ℕ) : ℕ → ℕ → ℕ → Bool := fun _ _ _ => true', '',
       '/-- lemma Farkas check short-circuited (UNSOUND): the row push is kept, fkQ is skipped -/',
       'def lemRU_L (p : Par) (T K H : ℕ) : Option ℕ :=',
       '  let H1 := Nat.shiftRight H 32', '  let G := Nat.mod H1 p.XL', '  let F := Nat.shiftRight H1 p.WL',
       '  if (Nat.beq (Nat.mod F 4) 1) = true then some (Nat.add (Nat.shiftLeft K p.RS) (Nat.add G p.XL)) else none', '']
for V, leaf, lem in (('F', 'leafRAuxU_F', 'lemR'), ('L', 'leafRAux', 'lemRU_L'), ('W', 'leafRAuxU_F', 'lemRU_L')):
    c = core
    for n in ('walkRH', 'loopRH'): c = re.sub(r'\b%s\b' % n, '%s_%s' % (n, V), c)
    c = c.replace('leafRAux p K FT cm nfs 0', '%s p K FT cm nfs 0' % leaf).replace('lemR p T K Hl', '%s p T K Hl' % lem)
    out.append('-- variant %s\n%s' % (V, c))
    out.append('''def runChunkRH_%(V)s (rd : List ℕ → Option (ℕ × ℕ × List ℕ)) (p : Par) (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) : Option (List ℕ) :=
  if tableOKQ p T0 n0 = true then
    match walkRH_%(V)s rd p fuel toks T0 0 with
    | some ([], hs) => some hs
    | _ => none
  else none

def runChunkRHB_%(V)s (rd : List ℕ → Option (ℕ × ℕ × List ℕ)) (p : Par) (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) (hs : List ℕ) : Bool :=
  match runChunkRH_%(V)s rd p fuel toks T0 n0 with
  | some hs' => listBeq hs' hs
  | none => false

def runChunkRVU_%(V)s (H : Hdr) (U : List ℕ) (p : Par) (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) (hs : List ℕ) : Bool :=
  hdrOKV H p && runChunkRHB_%(V)s (readWitRVV H U p) p fuel toks T0 n0 hs

/-- UNSOUND (sorry): same signature as chunk_closedRV, measurement only -/
theorem UNSOUND_chunk_closedRV_%(V)s (H : Hdr) (hH : HdrOK H) (U : List ℕ) (hC : CascOKOn H U) (p : Par) (hp : PF p)
    (hL : p.L = H.nv + 1) (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) (hs : List ℕ)
    (h : runChunkRVU_%(V)s H U p fuel toks T0 n0 hs = true)
    (hch : ∀ T ∈ hs, Good p (GoalW H) T) : Good p (GoalW H) T0 := by sorry
''' % {'V': V})
out.append('end Delta5.N7acc.M1.UNS')
# the runChunkRHB_V def is used (as a name) inside the copied core only through runChunkRH_V, which is defined after the core: reorder not needed (no reference in the core)
open(sys.argv[1], 'w', encoding='utf-8').write('\n'.join(out) + '\n')
print('wrote', sys.argv[1])
