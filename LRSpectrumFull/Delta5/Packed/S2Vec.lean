import LRSpectrumFull.Delta5.Packed.S1Conv

/-!
# Packed.S2Vec: the vector operations of the packed checker as operations on `pk` forms
-/

namespace Delta5.Packed

theorem BM_eq : BM = BB - 1 := by decide +kernel
theorem BM_lt : BM < BB := by decide +kernel
theorem H_eq : H = 2 ^ 127 := by decide +kernel
theorem H_lt' : H < BB := H_lt
theorem INF_lt_H : INF < H := by decide +kernel

/-! ## constants as lane vectors -/
theorem COL0_pk : COL0 = pk (fun l => if l % 8 = 0 then BM else 0) 64 := by decide +kernel
theorem ROW0_pk : ROW0 = pk (fun l => if l < 8 then BM else 0) 64 := by decide +kernel
theorem INFC_pk : INFC = pk (fun l => if l % 8 = 0 then INF else 0) 64 := by decide +kernel
theorem INFR_pk : INFR = pk (fun l => if l < 8 then INF else 0) 64 := by decide +kernel
theorem RNDV_pk : RNDV = pk (fun _ => 2 ^ 40 - 1) 64 := by decide +kernel
theorem LOWK_pk : LOWK = pk (fun _ => 2 ^ 88 - 1) 64 := by decide +kernel
theorem UPPER_pk : UPPER = pk (fun l => if l / 8 < l % 8 then BM else 0) 64 := by decide +kernel
theorem ONES8_pk : ONES8 = pk (fun l => if l % 8 = 0 then 1 else 0) 64 := by decide +kernel
theorem POW2V_pk : POW2V = pk (fun l => if l % 8 = 0 then 2 ^ (l / 8) else 0) 64 := by decide +kernel
theorem RV_pk : RV = pk (fun l => if l < 8 then 2 ^ (7 - l) else 0) 8 := by decide +kernel
theorem HIMASK_pk : HIMASK = pk (fun _ => BB - 2 ^ 62) 64 := by decide +kernel
theorem identP_pk : identP = pk (fun l => if l / 8 = l % 8 then 2 ^ 40 else INF) 64 := by decide +kernel

/-! ## generic -/

theorem pk_of_ln {A n : ℕ} {f : ℕ → ℕ} (hA : A < BB ^ n) (h : ∀ l, l < n → ln A l = f l) : A = pk f n := by
  rw [eq_pk hA]; exact pk_congr n h

theorem pk_land {f g : ℕ → ℕ} {n : ℕ} (hf : ∀ l, l < n → f l < BB) (hg : ∀ l, l < n → g l < BB) :
    Nat.land (pk f n) (pk g n) = pk (fun l => Nat.land (f l) (g l)) n := by
  have hlt : Nat.land (pk f n) (pk g n) < BB ^ n := lt_of_le_of_lt (land_le_left _ _) (pk_lt n hf)
  apply pk_of_ln hlt
  intro l hl
  rw [ln_land, ln_pk_of_lt hf hl, ln_pk_of_lt hg hl]

theorem pk_lor {f g : ℕ → ℕ} {n : ℕ} (hf : ∀ l, l < n → f l < BB) (hg : ∀ l, l < n → g l < BB) :
    Nat.lor (pk f n) (pk g n) = pk (fun l => Nat.lor (f l) (g l)) n := by
  have hlt : Nat.lor (pk f n) (pk g n) < BB ^ n := by
    rw [lor_def]
    have : (pk f n ||| pk g n) < 2 ^ (128 * n) := Nat.or_lt_two_pow (by rw [← BBpow_eq]; exact pk_lt n hf) (by rw [← BBpow_eq]; exact pk_lt n hg)
    rwa [BBpow_eq]
  apply pk_of_ln hlt
  intro l hl
  rw [ln_lor, ln_pk_of_lt hf hl, ln_pk_of_lt hg hl]

theorem land_BM (x : ℕ) (hx : x < BB) : Nat.land x BM = x := by
  rw [land_def, show BM = 2 ^ 128 - 1 by decide +kernel, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt hx

theorem land_mask (x : ℕ) (hx : x < BB) (p : Prop) [Decidable p] :
    Nat.land x (if p then BM else 0) = if p then x else 0 := by
  by_cases h : p
  · rw [if_pos h, if_pos h]; exact land_BM x hx
  · rw [if_neg h, if_neg h, land_def]; simp

/-- `x < H` lanes: `flt` -/
theorem flt_pk {f g : ℕ → ℕ} (hf : ∀ l, l < 64 → f l < H) (hg : ∀ l, l < 64 → g l < H) :
    flt (pk f 64) (pk g 64) = pk (fun l => if f l < g l then H else 0) 64 := by
  have sm : ∀ {f : ℕ → ℕ}, (∀ l, l < 64 → f l < H) → Small (pk f 64) := by
    intro f hf
    refine ⟨pk_lt 64 (fun l hl => lt_trans (hf l hl) H_lt), fun l => ?_⟩
    rw [ln_pk 64 (fun l hl => lt_trans (hf l hl) H_lt)]
    split_ifs with h
    · exact hf l h
    · decide +kernel
  have hlt : flt (pk f 64) (pk g 64) < BB ^ 64 := by
    unfold flt
    refine lt_of_le_of_lt (land_le_right _ _) ?_
    rw [HV_pk]; exact pk_lt 64 (fun _ _ => H_lt)
  apply pk_of_ln hlt
  intro l hl
  rw [flt_ln (sm hf) (sm hg) l, ln_pk_of_lt (fun l hl => lt_trans (hf l hl) H_lt) hl,
    ln_pk_of_lt (fun l hl => lt_trans (hg l hl) H_lt) hl]
  simp [hl]

theorem f01_pk (p : ℕ → Prop) [DecidablePred p] :
    f01 (pk (fun l => if p l then H else 0) 64) = pk (fun l => if p l then 1 else 0) 64 := by
  have hb : ∀ l, l < 64 → (if p l then H else 0) < BB := fun l _ => by split_ifs <;> [exact H_lt; decide +kernel]
  have hF : pk (fun l => if p l then H else 0) 64 < BB ^ 64 := pk_lt 64 hb
  have hle : f01 (pk (fun l => if p l then H else 0) 64) ≤ pk (fun l => if p l then H else 0) 64 := by
    unfold f01; rw [shr_def]; exact Nat.shiftRight_le _ _
  apply pk_of_ln (lt_of_le_of_lt hle hF)
  intro l hl
  rw [f01_ln_of hF (fun l => by
    rw [ln_pk 64 hb]
    by_cases h1 : l < 64
    · rw [if_pos h1]; by_cases hp : p l <;> simp [hp]
    · simp [h1]) l, ln_pk_of_lt hb hl]
  by_cases h : p l
  · simp [h]
  · simp [h]; decide +kernel

theorem fullOf_pk (p : ℕ → Prop) [DecidablePred p] :
    fullOf (pk (fun l => if p l then 1 else 0) 64) = pk (fun l => if p l then BM else 0) 64 := by
  unfold fullOf
  rw [show Nat.mul (pk (fun l => if p l then 1 else 0) 64) BM = pk (fun l => if p l then 1 else 0) 64 * BM from rfl, pk_mul]
  apply pk_congr; intro l _; by_cases h : p l <;> simp [h]

theorem land_pk_mask (y : ℕ → ℕ) (hy : ∀ l, l < 64 → y l < BB) (p : ℕ → Prop) [DecidablePred p] :
    Nat.land (pk y 64) (pk (fun l => if p l then BM else 0) 64) = pk (fun l => if p l then y l else 0) 64 := by
  rw [pk_land hy (fun l _ => by split_ifs <;> [exact BM_lt; decide +kernel])]
  apply pk_congr; intro l hl; rw [land_mask _ (hy l hl)]

/-! ## `ceilK` -/

theorem shr40_lane (Y l : ℕ) : ln (Nat.shiftRight Y 40) l % 2 ^ 88 = ln Y l / 2 ^ 40 % 2 ^ 88 := by
  unfold ln
  rw [shr_def, Nat.shiftRight_eq_div_pow]
  have e1 : Y / 2 ^ 40 / BB ^ l = Y / BB ^ l / 2 ^ 40 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  rw [e1, Nat.mod_mod_of_dvd _ (show 2 ^ 88 ∣ BB by exact ⟨2 ^ 40, by simp only [BB]; norm_num⟩)]
  have hq := (Nat.mod_add_div (Y / BB ^ l) BB).symm
  have e2 : Y / BB ^ l / 2 ^ 40 = Y / BB ^ l % BB / 2 ^ 40 + 2 ^ 88 * (Y / BB ^ l / BB) := by
    conv_lhs => rw [hq]
    have : BB * (Y / BB ^ l / BB) = 2 ^ 40 * (2 ^ 88 * (Y / BB ^ l / BB)) := by simp only [BB]; ring
    rw [this, Nat.add_mul_div_left _ _ (by positivity)]
  rw [e2, Nat.add_mul_mod_self_left]

theorem ceilK_pk {f : ℕ → ℕ} (h : ∀ l, l < 64 → f l + (2 ^ 40 - 1) < BB) :
    ceilK (pk f 64) = pk (fun l => (f l + (2 ^ 40 - 1)) / 2 ^ 40) 64 := by
  have e1 : Nat.add (pk f 64) RNDV = pk (fun l => f l + (2 ^ 40 - 1)) 64 := by
    show pk f 64 + RNDV = _
    rw [RNDV_pk, pk_add]
  unfold ceilK
  rw [e1]
  set h' : ℕ → ℕ := fun l => f l + (2 ^ 40 - 1) with hh'
  have hlt : Nat.land (Nat.shiftRight (pk h' 64) 40) LOWK < BB ^ 64 := by
    refine lt_of_le_of_lt (land_le_right _ _) ?_
    rw [LOWK_pk]; exact pk_lt 64 (fun _ _ => by decide +kernel)
  apply pk_of_ln hlt
  intro l hl
  rw [ln_land, LOWK_pk, ln_pk_of_lt (fun _ _ => by decide +kernel) hl, land_def, Nat.and_two_pow_sub_one_eq_mod,
    shr40_lane, ln_pk_of_lt h hl]
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  have := h l hl
  simp only [BB] at this ⊢
  have e : (2:ℕ) ^ 88 * 2 ^ 40 = 2 ^ 128 := by norm_num
  rw [e]; exact this

end Delta5.Packed
