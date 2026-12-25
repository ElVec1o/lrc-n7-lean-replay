import LRSpectrumFull.Delta5.Packed.S2Vec

/-!
# Packed.S3Upd: `updF` as an explicit lane function
-/

namespace Delta5.Packed

def InvM (M : ℕ) : Prop := M < BB ^ 64 ∧ ∀ l, ln M l ≤ INF

theorem INF_lt_BB : INF < BB := by decide +kernel
theorem lnM_lt_H {M : ℕ} (hM : InvM M) (l : ℕ) : ln M l < H := lt_of_le_of_lt (hM.2 l) INF_lt_H

/-! ## column / row extraction -/

theorem colv_pk (M i : ℕ) : colv M i = pk (fun l => if l % 8 = 0 then ln M (l + i) else 0) 64 := by
  have hlt : colv M i < BB ^ 64 := by
    unfold colv; refine lt_of_le_of_lt (land_le_right _ _) ?_
    rw [COL0_pk]; exact pk_lt 64 (fun _ _ => by split_ifs <;> [exact BM_lt; decide +kernel])
  apply pk_of_ln hlt
  intro l hl
  unfold colv
  rw [ln_land, show Nat.mul 128 i = 128 * i from rfl, ln_shr, COL0_pk,
    ln_pk_of_lt (fun _ _ => by split_ifs <;> [exact BM_lt; decide +kernel]) hl]
  by_cases h : l % 8 = 0
  · rw [if_pos h, if_pos h, land_BM _ (ln_lt _ _)]
  · rw [if_neg h, if_neg h, land_def]; simp

theorem rowv_pk (M j : ℕ) : rowv M j = pk (fun l => if l < 8 then ln M (l + 8 * j) else 0) 64 := by
  have hlt : rowv M j < BB ^ 64 := by
    unfold rowv; refine lt_of_le_of_lt (land_le_right _ _) ?_
    rw [ROW0_pk]; exact pk_lt 64 (fun _ _ => by split_ifs <;> [exact BM_lt; decide +kernel])
  apply pk_of_ln hlt
  intro l hl
  unfold rowv
  rw [ln_land, show Nat.mul 1024 j = 128 * (8 * j) by show 1024 * j = 128 * (8 * j); ring, ln_shr, ROW0_pk,
    ln_pk_of_lt (fun _ _ => by split_ifs <;> [exact BM_lt; decide +kernel]) hl]
  by_cases h : l < 8
  · rw [if_pos h, if_pos h, land_BM _ (ln_lt _ _)]
  · rw [if_neg h, if_neg h, land_def]; simp

/-! ## outer product of a column vector and a row vector -/

theorem outer_pk (x y : ℕ → ℕ) :
    Nat.mul (pk (fun l => if l % 8 = 0 then x (l / 8) else 0) 64) (pk (fun l => if l < 8 then y l else 0) 64)
      = pk (fun l => x (l / 8) * y (l % 8)) 64 := by
  have e8 : pk (fun l => if l < 8 then y l else 0) 64 = pk (fun l => if l < 8 then y l else 0) 8 :=
    pk_extend (by omega) (fun l h1 h2 => by simp [show ¬ l < 8 by omega])
  show pk _ 64 * pk _ 64 = _
  rw [e8, pk_mul_pk]
  rw [pk_extend (f := fun t => ∑ k ∈ Finset.range 8, if k ≤ t ∧ t - k < 64 then
      (if (t - k) % 8 = 0 then x ((t - k) / 8) else 0) * (if k < 8 then y k else 0) else 0)
    (n := 64) (m := 64 + 8) (by omega) (fun l h1 h2 => by
      apply Finset.sum_eq_zero
      intro k hk
      have := Finset.mem_range.1 hk
      by_cases h : k ≤ l ∧ l - k < 64
      · rw [if_pos h, if_neg (by omega)]; simp
      · rw [if_neg h])]
  apply pk_congr
  intro t ht
  rw [Finset.sum_eq_single (t % 8)]
  · have h1 : t % 8 ≤ t ∧ t - t % 8 < 64 := ⟨by omega, by omega⟩
    have h2 : (t - t % 8) % 8 = 0 := by omega
    have h3 : (t - t % 8) / 8 = t / 8 := by omega
    rw [if_pos h1, if_pos h2, if_pos (show t % 8 < 8 by omega), h3]
  · intro k hk hne
    have hk8 := Finset.mem_range.1 hk
    by_cases h1 : k ≤ t ∧ t - k < 64
    · rw [if_pos h1, if_neg (by omega)]; simp
    · rw [if_neg h1]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

theorem outer_pk' (u v : ℕ → ℕ) (hu : ∀ l, l < 64 → l % 8 ≠ 0 → u l = 0) (hv : ∀ l, l < 64 → 8 ≤ l → v l = 0) :
    Nat.mul (pk u 64) (pk v 64) = pk (fun l => u (8 * (l / 8)) * v (l % 8)) 64 := by
  have e1 : pk u 64 = pk (fun l => if l % 8 = 0 then u (8 * (l / 8)) else 0) 64 := by
    apply pk_congr; intro l hl
    by_cases h : l % 8 = 0
    · rw [if_pos h]; congr 1; omega
    · rw [if_neg h]; exact hu l hl h
  have e2 : pk v 64 = pk (fun l => if l < 8 then v l else 0) 64 := by
    apply pk_congr; intro l hl
    by_cases h : l < 8
    · rw [if_pos h]
    · rw [if_neg h]; exact hv l hl (by omega)
  have ho := outer_pk (fun a => u (8 * a)) v
  simp only at ho
  rw [e1, e2, ho]

theorem land01_pk (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q] :
    Nat.land (pk (fun l => if p l then 1 else 0) 64) (pk (fun l => if q l then 1 else 0) 64)
      = pk (fun l => if p l ∧ q l then 1 else 0) 64 := by
  rw [pk_land (fun l _ => by split_ifs <;> decide +kernel) (fun l _ => by split_ifs <;> decide +kernel)]
  apply pk_congr; intro l _
  by_cases hp : p l <;> by_cases hq : q l <;> simp [hp, hq, land_def]

theorem landH_pk (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q] :
    Nat.land (pk (fun l => if p l then H else 0) 64) (pk (fun l => if q l then H else 0) 64)
      = pk (fun l => if p l ∧ q l then H else 0) 64 := by
  rw [pk_land (fun l _ => by split_ifs <;> [exact H_lt; decide +kernel]) (fun l _ => by split_ifs <;> [exact H_lt; decide +kernel])]
  apply pk_congr; intro l _
  by_cases hp : p l <;> by_cases hq : q l <;> simp [hp, hq, land_def]

theorem mul01_pk (p : ℕ → Prop) [DecidablePred p] (k : ℕ) :
    Nat.mul (pk (fun l => if p l then 1 else 0) 64) k = pk (fun l => if p l then k else 0) 64 := by
  show pk _ 64 * k = _
  rw [pk_mul]; apply pk_congr; intro l _; by_cases h : p l <;> simp [h]

/-! ## the closure update as an explicit lane function -/

def ceilN (n : ℕ) : ℕ := (n + (2 ^ 40 - 1)) / 2 ^ 40

abbrev iC (l : ℕ) : ℕ := if l % 8 = 0 then INF else 0
abbrev iR (l : ℕ) : ℕ := if l < 8 then INF else 0
def cfL (M i l : ℕ) : ℕ := if l % 8 = 0 then ln M (l + i) else 0
def rfL (M j l : ℕ) : ℕ := if l < 8 then ln M (l + 8 * j) else 0
def xmL (M i c l : ℕ) : ℕ := ceilN ((if cfL M i l < iC l then cfL M i l else 0) * c)
abbrev e2L (M i c l : ℕ) : Prop := cfL M i l < iC l ∧ xmL M i c l < iC l
abbrev e3L (M j l : ℕ) : Prop := rfL M j l < iR l
def candL (M i j c l : ℕ) : ℕ :=
  ceilN ((if e2L M i c (8 * (l / 8)) then xmL M i c (8 * (l / 8)) else 0) * (if e3L M j (l % 8) then rfL M j (l % 8) else 0))
abbrev selL (M i j c l : ℕ) : Prop := e2L M i c (8 * (l / 8)) ∧ e3L M j (l % 8) ∧ candL M i j c l < ln M l

theorem INF_pos : 0 < INF := by decide +kernel
theorem iC_le (l : ℕ) : iC l ≤ INF := by unfold iC; split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
theorem iR_le (l : ℕ) : iR l ≤ INF := by unfold iR; split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
theorem num_mul : ∀ a b : ℕ, a ≤ INF → b < CMAX → a * b + (2 ^ 40 - 1) < BB := by
  intro a b ha hb
  have : a * b ≤ INF * CMAX := Nat.mul_le_mul ha hb.le
  have h2 : INF * CMAX + (2 ^ 40 - 1) < BB := by decide +kernel
  omega
theorem num_mul2 : ∀ a b : ℕ, a ≤ INF → b ≤ INF → a * b + (2 ^ 40 - 1) < BB := by
  intro a b ha hb
  have : a * b ≤ INF * INF := Nat.mul_le_mul ha hb
  have h2 : INF * INF + (2 ^ 40 - 1) < BB := by decide +kernel
  omega
theorem ceilN_lt_H : ∀ n : ℕ, n + (2 ^ 40 - 1) < BB → ceilN n < H := by
  intro n hn
  unfold ceilN
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  have h3 : BB ≤ H * 2 ^ 40 := by decide +kernel
  exact lt_of_lt_of_le hn h3

theorem cfL_le {M : ℕ} (hM : InvM M) (i l : ℕ) : cfL M i l ≤ INF := by
  unfold cfL; split_ifs
  · exact hM.2 _
  · exact Nat.zero_le _
theorem rfL_le {M : ℕ} (hM : InvM M) (j l : ℕ) : rfL M j l ≤ INF := by
  unfold rfL; split_ifs
  · exact hM.2 _
  · exact Nat.zero_le _
theorem xmL_lt {M : ℕ} (hM : InvM M) (i c : ℕ) (hc : c < CMAX) (l : ℕ) : xmL M i c l < H := by
  unfold xmL
  apply ceilN_lt_H
  apply num_mul _ _ _ hc
  split_ifs
  · exact cfL_le hM i l
  · exact Nat.zero_le _

def uE1 (M i : ℕ) : ℕ := f01 (flt (colv M i) INFC)
def uXv (M i c : ℕ) : ℕ := ceilK (Nat.mul (Nat.land (colv M i) (fullOf (uE1 M i))) c)
def uE2 (M i c : ℕ) : ℕ := Nat.land (uE1 M i) (f01 (flt (uXv M i c) INFC))
def uE3 (M j : ℕ) : ℕ := f01 (flt (rowv M j) INFR)
def uCand (M i j c : ℕ) : ℕ :=
  ceilK (Nat.mul (Nat.land (uXv M i c) (fullOf (uE2 M i c))) (Nat.land (rowv M j) (fullOf (uE3 M j))))
def uS (M i j c : ℕ) : ℕ :=
  fullOf (f01 (Nat.land (flt (uCand M i j c) M) (Nat.mul (Nat.mul (uE2 M i c) (uE3 M j)) H)))

theorem updF_eq (M i j c : ℕ) :
    updF M i j c = Nat.add (Nat.sub M (Nat.land M (uS M i j c))) (Nat.land (uCand M i j c) (uS M i j c)) := rfl

theorem updF_pk {M : ℕ} (hM : InvM M) (i j c : ℕ) (hc : c < CMAX) :
    updF M i j c = pk (fun l => if selL M i j c l then candL M i j c l else ln M l) 64 := by
  have hlnH := lnM_lt_H hM
  have hcfH : ∀ l, cfL M i l < H := fun l => lt_of_le_of_lt (cfL_le hM i l) INF_lt_H
  have hrfH : ∀ l, rfL M j l < H := fun l => lt_of_le_of_lt (rfL_le hM j l) INF_lt_H
  have hiCH : ∀ l, iC l < H := fun l => lt_of_le_of_lt (iC_le l) INF_lt_H
  have hiRH : ∀ l, iR l < H := fun l => lt_of_le_of_lt (iR_le l) INF_lt_H
  have hC : colv M i = pk (cfL M i) 64 := colv_pk M i
  have hR : rowv M j = pk (rfL M j) 64 := rowv_pk M j
  have hINFC : INFC = pk iC 64 := INFC_pk
  have hINFR : INFR = pk iR 64 := INFR_pk
  have hE1 : uE1 M i = pk (fun l => if cfL M i l < iC l then 1 else 0) 64 := by
    unfold uE1
    rw [hC, hINFC, flt_pk (fun l _ => hcfH l) (fun l _ => hiCH l), f01_pk]
  have hXm : Nat.land (colv M i) (fullOf (uE1 M i))
      = pk (fun l => if cfL M i l < iC l then cfL M i l else 0) 64 := by
    rw [hE1, fullOf_pk, hC, land_pk_mask _ (fun l _ => lt_of_lt_of_le (hcfH l) H_lt.le)]
  have hbX : ∀ l, l < 64 → (if cfL M i l < iC l then cfL M i l else 0) * c + (2 ^ 40 - 1) < BB := by
    intro l _
    apply num_mul _ _ _ hc
    split_ifs
    · exact cfL_le hM i l
    · exact Nat.zero_le _
  have hXv : uXv M i c = pk (xmL M i c) 64 := by
    unfold uXv
    rw [hXm]
    show ceilK (pk _ 64 * c) = _
    rw [pk_mul]
    rw [ceilK_pk (fun l hl => hbX l hl)]
    rfl
  have hE2 : uE2 M i c = pk (fun l => if e2L M i c l then 1 else 0) 64 := by
    unfold uE2
    rw [hXv, hE1, hINFC, flt_pk (fun l _ => xmL_lt hM i c hc l) (fun l _ => hiCH l), f01_pk, land01_pk]
  have hE3 : uE3 M j = pk (fun l => if e3L M j l then 1 else 0) 64 := by
    unfold uE3
    rw [hR, hINFR, flt_pk (fun l _ => hrfH l) (fun l _ => hiRH l), f01_pk]
  have hu0 : ∀ l, e2L M i c l → l % 8 = 0 := by
    intro l h
    by_contra hn
    have := h.1
    simp [cfL, iC, hn] at this
  have hu1 : ∀ l, e2L M i c l → xmL M i c l ≤ INF := fun l h => le_trans h.2.le (iC_le l)
  have hv0 : ∀ l, e3L M j l → l < 8 := by
    intro l h
    by_contra hn
    have := h
    simp [rfL, iR, hn] at this
  have hv1 : ∀ l, e3L M j l → rfL M j l ≤ INF := fun l h => le_trans h.le (iR_le l)
  have hXm2 : Nat.land (uXv M i c) (fullOf (uE2 M i c)) = pk (fun l => if e2L M i c l then xmL M i c l else 0) 64 := by
    rw [hE2, fullOf_pk, hXv, land_pk_mask _ (fun l _ => lt_of_lt_of_le (xmL_lt hM i c hc l) H_lt.le)]
  have hRm : Nat.land (rowv M j) (fullOf (uE3 M j)) = pk (fun l => if e3L M j l then rfL M j l else 0) 64 := by
    rw [hE3, fullOf_pk, hR, land_pk_mask _ (fun l _ => lt_of_lt_of_le (hrfH l) H_lt.le)]
  have hCand : uCand M i j c = pk (candL M i j c) 64 := by
    unfold uCand
    rw [hXm2, hRm, outer_pk' _ _ (fun l _ hl => by
        rw [if_neg]; intro h; exact hl (hu0 l h)) (fun l _ hl => by
        rw [if_neg]; intro h; have := hv0 l h; omega)]
    rw [ceilK_pk (fun l hl => by
      apply num_mul2
      · split_ifs with h
        · exact hu1 _ h
        · exact Nat.zero_le _
      · split_ifs with h
        · exact hv1 _ h
        · exact Nat.zero_le _)]
    rfl
  have hCandH : ∀ l, candL M i j c l < H := by
    intro l
    unfold candL
    apply ceilN_lt_H
    apply num_mul2
    · split_ifs with h
      · exact hu1 _ h
      · exact Nat.zero_le _
    · split_ifs with h
      · exact hv1 _ h
      · exact Nat.zero_le _
  have hMeq : M = pk (ln M) 64 := eq_pk hM.1
  have hF : flt (uCand M i j c) M = pk (fun l => if candL M i j c l < ln M l then H else 0) 64 := by
    have := flt_pk (f := candL M i j c) (g := ln M) (fun l _ => hCandH l) (fun l _ => hlnH l)
    rw [← hMeq] at this
    rw [hCand]; exact this
  have hE23 : Nat.mul (Nat.mul (uE2 M i c) (uE3 M j)) H = pk (fun l => if e2L M i c (8 * (l / 8)) ∧ e3L M j (l % 8) then H else 0) 64 := by
    rw [hE2, hE3, outer_pk' _ _ (fun l _ hl => by
        rw [if_neg]; intro h; exact hl (hu0 l h)) (fun l _ hl => by
        rw [if_neg]; intro h; have := hv0 l h; omega)]
    show pk _ 64 * H = _
    rw [pk_mul]
    apply pk_congr; intro l _
    by_cases h1 : e2L M i c (8 * (l / 8)) <;> by_cases h2 : e3L M j (l % 8) <;> simp [h1, h2]
  have hS : uS M i j c = pk (fun l => if selL M i j c l then BM else 0) 64 := by
    unfold uS
    rw [hF, hE23, landH_pk, f01_pk, fullOf_pk]
    apply pk_congr; intro l _
    by_cases h1 : candL M i j c l < ln M l <;> by_cases h2 : e2L M i c (8 * (l / 8)) <;>
      by_cases h3 : e3L M j (l % 8) <;> simp [selL, h1, h2, h3]
  rw [updF_eq, hS, hCand]
  have hmm : Nat.land M (pk (fun l => if selL M i j c l then BM else 0) 64)
      = pk (fun l => if selL M i j c l then ln M l else 0) 64 := by
    have := land_pk_mask (ln M) (fun l _ => ln_lt M l) (selL M i j c)
    rwa [← hMeq] at this
  have hcc : Nat.land (pk (candL M i j c) 64) (pk (fun l => if selL M i j c l then BM else 0) 64)
      = pk (fun l => if selL M i j c l then candL M i j c l else 0) 64 :=
    land_pk_mask _ (fun l _ => lt_trans (hCandH l) H_lt) _
  rw [hmm, hcc]
  have e1 : Nat.sub M (pk (fun l => if selL M i j c l then ln M l else 0) 64)
      = pk (fun l => ln M l - (if selL M i j c l then ln M l else 0)) 64 := by
    calc Nat.sub M (pk (fun l => if selL M i j c l then ln M l else 0) 64)
        = Nat.sub (pk (ln M) 64) (pk (fun l => if selL M i j c l then ln M l else 0) 64) := by rw [← hMeq]
      _ = _ := pk_sub 64 (fun l _ => by split_ifs <;> omega)
  rw [e1]
  show pk _ 64 + pk _ 64 = _
  rw [pk_add]
  apply pk_congr; intro l _
  beta_reduce
  split_ifs <;> omega

end Delta5.Packed
