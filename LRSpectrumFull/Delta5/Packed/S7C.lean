import Mathlib
import LRSpectrumFull.Delta5.Packed.S7B

/-!
# Packed.S7C: the root check
-/

namespace Delta5.Packed
open Delta5.N7K4 (Valid Hit mkE okE TT)

theorem identX_eq : identX = Delta5.N7K4.identMat := by decide +kernel

theorem identP_inv : InvM identP := by
  rw [identP_pk]
  apply InvM_of_lanes
  intro l _
  split_ifs
  · exact le_of_lt (by decide +kernel)
  · exact le_rfl

theorem identP_valid (z : ℕ → ℝ) : ValidL identP z := by
  intro l hl hlt
  have hb : ∀ l, l < 64 → (fun l => if l / 8 = l % 8 then 2 ^ 40 else INF) l < BB := by
    intro l _
    show (if l / 8 = l % 8 then 2 ^ 40 else INF) < BB
    split_ifs
    · decide +kernel
    · exact INF_lt_BB
  rw [identP_pk, ln_pk_of_lt hb hl] at hlt ⊢
  by_cases hd : l / 8 = l % 8
  · simp only [hd, if_true]
    push_cast; linarith
  · simp only [hd, if_false] at hlt
    exact absurd hlt (lt_irrefl _)

/-- every region constraint is in range, with `q > 0` and a small `cfix` -/
def bOK : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (i, j, p, q) :: cs => Nat.blt 0 q && Nat.blt i 8 && Nat.blt j 8 && Nat.blt (cfix p q) CMAX && bOK cs

/-- the region matrices, as folds (the structural `regionP` of `Core` is avoided: the kernel blows up on its
unfolding equation) -/
def regionS (cs : List (ℕ × ℕ × ℕ × ℕ)) (M : ℕ) : ℕ :=
  cs.foldl (fun M c => updF M c.1 c.2.1 (cfix c.2.2.1 c.2.2.2)) M

def regionXS (cs : List (ℕ × ℕ × ℕ × ℕ)) (X : ℕ) : ℕ :=
  cs.foldl (fun X c => xset X (Nat.add (Nat.mul 8 c.1) c.2.1) (mkx c.2.2.1 c.2.2.2)) X

def rootOKS (cs : List (ℕ × ℕ × ℕ × ℕ)) (M X : ℕ) : Bool :=
  bOK cs && Nat.beq (regionS cs identP) M && Nat.beq (regionXS cs identX) X

def ConsP (z : ℕ → ℝ) (cs : List (ℕ × ℕ × ℕ × ℕ)) : Prop :=
  ∀ c ∈ cs, z c.1 * (c.2.2.2 : ℝ) ≤ (c.2.2.1 : ℝ) * z c.2.1

theorem region_valid (z : ℕ → ℝ) (hpos : ∀ k, k ≤ 7 → 0 < z k) :
    ∀ (cs : List (ℕ × ℕ × ℕ × ℕ)) (M X : ℕ), bOK cs = true → ConsP z cs → InvM M → ValidL M z → Valid X z →
      InvM (regionS cs M) ∧ ValidL (regionS cs M) z ∧ Valid (regionXS cs X) z := by
  intro cs
  induction cs with
  | nil => intro M X _ _ hM hV hX; exact ⟨hM, hV, hX⟩
  | cons c cs ih =>
    intro M X hb hc hM hV hX
    obtain ⟨i, j, p, q⟩ := c
    simp only [bOK, Bool.and_eq_true, Nat.blt_eq] at hb
    obtain ⟨⟨⟨⟨hq, hi⟩, hj⟩, hcf⟩, hrest⟩ := hb
    have h0 := hc (i, j, p, q) List.mem_cons_self
    have hX1 : Valid (xset X (Nat.add (Nat.mul 8 i) j) (mkx p q)) z :=
      valid_cond_xset hX true i j p q hi hj h0
    have hM1 : InvM (updF M i j (cfix p q)) := updF_inv hM i j _ hcf
    have hV1 : ValidL (updF M i j (cfix p q)) z :=
      updF_valid hM hV hpos hi hj hcf (edge_of z i j p q hq (hpos j (by omega)) h0)
    have key := ih (updF M i j (cfix p q)) (xset X (Nat.add (Nat.mul 8 i) j) (mkx p q)) hrest
      (fun c' hc' => hc c' (List.mem_cons_of_mem _ hc')) hM1 hV1 hX1
    unfold regionS regionXS at key ⊢
    rw [List.foldl_cons, List.foldl_cons]
    exact key

theorem rootOKS_valid (z : ℕ → ℝ) (hpos : ∀ k, k ≤ 7 → 0 < z k) (cs : List (ℕ × ℕ × ℕ × ℕ)) (M X : ℕ)
    (h : rootOKS cs M X = true) (hc : ConsP z cs) : InvM M ∧ ValidL M z ∧ Valid X z := by
  unfold rootOKS at h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨hb, hP⟩, hX⟩ := h
  have := region_valid z hpos cs identP identX hb hc identP_inv (identP_valid z)
    (by rw [identX_eq]; exact Delta5.N7K4.valid_ident z)
  rw [hP, hX] at this
  exact this

end Delta5.Packed
