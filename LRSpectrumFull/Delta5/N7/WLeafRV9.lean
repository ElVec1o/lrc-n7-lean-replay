import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafRV8

/-!
# N7.WLeafRV9: the verified packed reader `readWitRV` and `RdSound` (RDSOUND_R5)

`readWitRV` is `readWitR` with runtime range checks (header-level `hdrOKV`, per-token `tokOK`, `k < n`) and the pair rows computed
without per-pair lane checks (`pairOutV`).
-/

namespace Delta5.N7acc.Q
open Delta5.N7acc

/-- header-level checks (once per chunk) -/
def hdrOKV (H : Hdr) (p : Par) : Bool :=
  Nat.beq p.L (H.nv + 1) && decide (2 ≤ H.n) && decide (2 * H.n ≤ H.nv + 2) && decide (2 ≤ H.sc) &&
    decide (4 * (2 ^ (H.n + 1) + 3 * H.sc + 6 * (H.n : ℤ)) < (p.beta : ℤ)) &&
    H.wins.all fun w => decide (0 < w.1) && decide (4 * |w.2.1| < (p.beta : ℤ)) && decide (4 * |w.2.2| < (p.beta : ℤ))

def k0V (H : Hdr) (p : Par) (bid k w : ℕ) (ms : List ℕ) : Option (ℕ × ℕ) :=
  match H.wins[w]? with
  | none => none
  | some (j, a8, b8) =>
    if (Nat.blt k H.n && ms.all (tokOK p H.sc.toNat j.toNat)) = true then
      let sc := H.sc.toNat
      let jj := Nat.mul sc j.toNat
      let jv := jvP H p sc bid k
      let jf := jv.1
      let lowsN := addI p.bones a8 (unitQ p 0) :: lowList H p sc jj ms 0
      let upsN := addI p.bones b8 (unitQ p 0) :: upList H p sc jj ms 0
      some (pairOutV p (Nat.beq jf 0) lowsN upsN (Nat.add p.bones jf) upsN.length lowsN.length 0 (jv.2.1, jv.2.2))
    else none

/-- the verified packed reader (kind 0 only) -/
def readWitRV (H : Hdr) (p : Par) : List ℕ → Option (ℕ × ℕ × List ℕ)
  | [] => none
  | kind :: ts =>
    if kind = 0 then
      match ts with
      | bid :: k :: w :: ts' =>
        match readNats k ts' with
        | none => none
        | some (ms, ts'') =>
          match k0V H p bid k w ms with
          | none => none
          | some (FT, nf) => some (FT, nf, ts'')
      | _ => none
    else none

def runChunkR5V (H : Hdr) (p : Par) (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) : Bool :=
  hdrOKV H p && runChunkR (readWitRV H p) p fuel toks T0 n0

structure HdrFacts (H : Hdr) (p : Par) : Prop where
  hL : p.L = H.nv + 1
  h2n : 2 ≤ H.n
  h2nv : 2 * H.n ≤ H.nv + 2
  hsc : 2 ≤ H.sc
  hB : 4 * (2 ^ (H.n + 1) + 3 * H.sc + 6 * (H.n : ℤ)) < (p.beta : ℤ)
  hw : ∀ w ∈ H.wins, 0 < w.1 ∧ 4 * |w.2.1| < (p.beta : ℤ) ∧ 4 * |w.2.2| < (p.beta : ℤ)

lemma hdrOKV_facts (H : Hdr) (p : Par) (h : hdrOKV H p = true) : HdrFacts H p := by
  unfold hdrOKV at h
  simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, fun w hw => by have := h6 w hw; simpa [and_assoc] using this⟩

lemma jz_eq (p : Par) (nv : ℕ) (hL : p.L = nv + 1) (jP : ℕ × ℕ × ℕ) (jS : Row × List Row) (hJ : JvOK p nv jP jS) :
    Nat.beq jP.1 0 = jS.1.all (· == 0) := by
  have hlen : jS.1.length = p.L := hJ.fit.1.1
  have hZpos : ∀ l, (0 : ℤ) < (ZZ p) ^ l := fun l => by unfold ZZ; positivity
  apply Bool.eq_iff_iff.2
  simp only [Nat.beq_eq, List.all_eq_true, beq_iff_eq]
  constructor
  · intro h0
    have hlz : lzR p jS.1 = 0 := by rw [← hJ.lz, h0]; simp
    have hall : ∀ l ∈ Finset.range p.L, cf jS.1 l * (ZZ p) ^ l = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun l hl => mul_nonneg (hJ.nonneg l (Finset.mem_range.1 hl)) (hZpos l).le)).1 hlz
      exact this
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    have hi' : i < p.L := by omega
    have := hall i (Finset.mem_range.2 hi')
    rcases mul_eq_zero.1 this with h | h
    · have e : cf jS.1 i = jS.1[i] := by unfold cf; rw [List.getD_eq_getElem _ _ hi]
      rw [← e]; exact h
    · exact absurd h (hZpos i).ne'
  · intro hall
    have hlz : lzR p jS.1 = 0 := by
      unfold lzR
      apply Finset.sum_eq_zero
      intro l hl
      have hl' := Finset.mem_range.1 hl
      have : cf jS.1 l = 0 := by
        have hi : l < jS.1.length := by omega
        have e : cf jS.1 l = jS.1[l] := by unfold cf; rw [List.getD_eq_getElem _ _ hi]
        rw [e]; exact hall _ (List.getElem_mem hi)
      rw [this]; simp
    have : ((jP.1 : ℕ) : ℤ) = 0 := by rw [hJ.lz, hlz]
    exact_mod_cast this

lemma head_pack (p : Par) (hp : PF p) (nv : ℕ) (hL : p.L = nv + 1) (a : ℤ) (ha : 4 * |a| < (p.beta : ℤ)) :
    addI p.bones a (unitQ p 0) = packQ p (ent nv [(0, a)]) ∧ RowFit p (ent nv [(0, a)]) ∧
      ∀ l < p.L, 4 * |cf (ent nv [(0, a)]) l| < (p.beta : ℤ) := by
  have hb : ∀ e ∈ [((0 : ℕ), a)], e.1 < p.L := by
    intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl; have := hp.hL1; simp; omega
  have hf : 4 * (([((0 : ℕ), a)] : List (ℕ × ℤ)).map fun e => |e.2|).sum < (p.beta : ℤ) := by simpa using ha
  have hnn := ent_nonneg p hp nv hL _ hb hf
  have hu := unitQ_cast p 0
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, pow_zero, mul_one] at hnn
  have hef := ent_fit p nv hL _ hf
  refine ⟨?_, hef⟩
  apply ent_pack p hp nv hL _ hb hf
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, pow_zero, mul_one]
  rw [addI_cast _ _ _ (by rw [hu]; simpa using hnn), hu]; simp

end Delta5.N7acc.Q

#print axioms Delta5.N7acc.Q.hdrOKV_facts
#print axioms Delta5.N7acc.Q.jz_eq
#print axioms Delta5.N7acc.Q.head_pack
