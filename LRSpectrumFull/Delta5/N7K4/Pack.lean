import Mathlib
import LRSpectrumFull.Delta5.N7K4.Core

/-!
# N7K4.Pack: the packed matrix, validity of entries, soundness of the matrix updates

`okE z a b e` : the digit `e = p 2^128 + q` is a valid bound `z a * q ≤ p * z b` (or `p = 0`).
`Valid M z` : all 64 digits of `M` are valid for `z`.
Main results: `valid_applyIdx` (a split edge, any index list), `regionMat_valid`.
-/

namespace Delta5.N7K4

theorem T_pos : 0 < T := by unfold T; norm_num
theorem TT_pos : 0 < TT := by unfold TT; norm_num
theorem TT_eq : TT = T * T := by unfold TT T; norm_num
theorem TTpow_pos (k : ℕ) : 0 < TT ^ k := pow_pos TT_pos k

theorem dig_lt (M k : ℕ) : dig M k < TT := Nat.mod_lt _ TT_pos

/-! ## digit replacement -/

/-- digits of `lo + P * w` where `lo < P = TT^k`. -/
theorem dig_aux (k : ℕ) (lo w : ℕ) (hlo : lo < TT ^ k) (j : ℕ) :
    dig (lo + TT ^ k * w) j = if j < k then dig lo j else (w / TT ^ (j - k)) % TT := by
  unfold dig
  split_ifs with hj
  · obtain ⟨m, hm⟩ : ∃ m, k = j + 1 + m := ⟨k - j - 1, by omega⟩
    have hP : TT ^ k = TT ^ j * (TT * TT ^ m) := by rw [hm, pow_add, pow_add, pow_one]; ring
    have h1 : lo + TT ^ k * w = lo + TT ^ j * ((TT * TT ^ m) * w) := by rw [hP]; ring
    rw [h1, Nat.add_mul_div_left _ _ (TTpow_pos j)]
    have h2 : (TT * TT ^ m) * w = TT * (TT ^ m * w) := by ring
    rw [h2, Nat.add_mul_mod_self_left]
  · have hjk : k ≤ j := by omega
    obtain ⟨m, hm⟩ : ∃ m, j = k + m := ⟨j - k, by omega⟩
    have hmk : j - k = m := by omega
    rw [hmk, hm, pow_add, ← Nat.div_div_eq_div_mul]
    have : (lo + TT ^ k * w) / TT ^ k = w := by
      rw [Nat.add_mul_div_left _ _ (TTpow_pos k), Nat.div_eq_of_lt hlo, zero_add]
    rw [this]

theorem dig_setd (M k v : ℕ) (hv : v < TT) (j : ℕ) :
    dig (setd M k v) j = if j = k then v else dig M j := by
  have hP := TTpow_pos k
  set P := TT ^ k with hPdef
  set lo := M % P with hlo
  set q := M / P with hq
  set d := q % TT with hd
  set hi := q / TT with hhi
  have hM : M = lo + P * q := (Nat.mod_add_div M P).symm
  have hq' : q = d + TT * hi := (Nat.mod_add_div q TT).symm
  have hlolt : lo < P := Nat.mod_lt _ hP
  have hdig : dig M k = d := by unfold dig; rw [← hPdef]
  have hset : setd M k v = lo + P * (v + TT * hi) := by
    unfold setd
    rw [hdig, ← hPdef]
    have this : M = lo + P * (d + TT * hi) := by rw [← hq']; exact hM
    have e : M = (lo + P * (TT * hi)) + d * P := by rw [this]; ring
    rw [e, Nat.add_sub_cancel]; ring
  have hMeq : M = lo + P * (d + TT * hi) := by rw [← hq']; exact hM
  rw [hset]
  rw [dig_aux k lo _ hlolt j]
  have hM2 : dig M j = if j < k then dig lo j else ((d + TT * hi) / TT ^ (j - k)) % TT := by
    conv_lhs => rw [hMeq]
    exact dig_aux k lo _ hlolt j
  rw [hM2]
  by_cases hjk : j < k
  · simp [hjk, show j ≠ k by omega]
  · by_cases hjeq : j = k
    · subst hjeq
      simp only [Nat.sub_self, pow_zero, Nat.div_one, lt_irrefl, if_false, if_true]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
    · have hj1 : k + 1 ≤ j := by omega
      obtain ⟨m, hm⟩ : ∃ m, j - k = m + 1 := ⟨j - k - 1, by omega⟩
      have hx : ∀ x, x < TT → ((x + TT * hi) / TT ^ (j - k)) % TT = (hi / TT ^ m) % TT := by
        intro x hx
        rw [hm, pow_succ, mul_comm (TT ^ m) TT, ← Nat.div_div_eq_div_mul]
        rw [Nat.add_mul_div_left _ _ TT_pos, Nat.div_eq_of_lt hx, zero_add]
      simp [hjk, hjeq, hx v hv, hx d (Nat.mod_lt _ TT_pos)]

/-! ## entries -/

theorem eP_noB : eP noB = 0 := by unfold eP noB T; norm_num
theorem eQ_noB : eQ noB = 1 := by unfold eQ noB T; norm_num

def okE (z : ℕ → ℝ) (a b e : ℕ) : Prop := eP e = 0 ∨ z a * (eQ e : ℝ) ≤ (eP e : ℝ) * z b

theorem okE_noB (z : ℕ → ℝ) (a b : ℕ) : okE z a b noB := Or.inl eP_noB

theorem mkE_lt (p q : ℕ) : mkE p q < TT := by
  unfold mkE
  cases h : (Nat.blt p T && Nat.blt q T)
  · simp only [cond_false]; unfold TT; norm_num
  · simp only [cond_true]
    simp only [Bool.and_eq_true, Nat.blt_eq] at h
    rw [TT_eq]
    nlinarith [h.1, h.2]

theorem mkE_ok (z : ℕ → ℝ) (a b p q : ℕ) (h : z a * (q : ℝ) ≤ (p : ℝ) * z b) : okE z a b (mkE p q) := by
  unfold mkE
  cases hc : (Nat.blt p T && Nat.blt q T)
  · exact okE_noB z a b
  · simp only [Bool.and_eq_true, Nat.blt_eq] at hc
    simp only [cond_true]
    right
    have h1 : eP (p * T + q) = p := by
      unfold eP; rw [mul_comm, Nat.mul_add_div T_pos, Nat.div_eq_of_lt hc.2, add_zero]
    have h2 : eQ (p * T + q) = q := by
      unfold eQ; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc.2]
    rw [h1, h2]; exact h

theorem mkE_lt' (p q : ℕ) : mkE p q < TT := mkE_lt p q

theorem redE_ok (z : ℕ → ℝ) (a b p q : ℕ) (h : z a * (q : ℝ) ≤ (p : ℝ) * z b) : okE z a b (redE p q) := by
  unfold redE
  by_cases hg : Nat.gcd p q = 0
  · have hp : p = 0 := Nat.eq_zero_of_gcd_eq_zero_left hg
    have hq : q = 0 := Nat.eq_zero_of_gcd_eq_zero_right hg
    subst hp; subst hq
    simp only [Nat.zero_div]
    apply mkE_ok; simp
  · have hgpos : 0 < Nat.gcd p q := Nat.pos_of_ne_zero hg
    obtain ⟨p', hp'⟩ := Nat.gcd_dvd_left p q
    obtain ⟨q', hq'⟩ := Nat.gcd_dvd_right p q
    set g := Nat.gcd p q
    have e1 : p / g = p' := by rw [hp']; exact Nat.mul_div_cancel_left _ hgpos
    have e2 : q / g = q' := by rw [hq']; exact Nat.mul_div_cancel_left _ hgpos
    rw [e1, e2]
    apply mkE_ok
    have hgr : (0 : ℝ) < g := by exact_mod_cast hgpos
    rw [hp', hq'] at h
    push_cast at h
    nlinarith

theorem mulE_lt (x y : ℕ) : mulE x y < TT := by
  unfold mulE
  cases h : (Nat.beq (eP x) 0 || Nat.beq (eP y) 0)
  · simp only [cond_false]; unfold redE; exact mkE_lt _ _
  · simp only [cond_true]; unfold noB TT; norm_num

theorem mulE_ok (z : ℕ → ℝ) (a b c x y : ℕ) (hx : okE z a b x) (hy : okE z b c y) : okE z a c (mulE x y) := by
  unfold mulE
  cases h : (Nat.beq (eP x) 0 || Nat.beq (eP y) 0)
  · simp only [cond_false]
    simp only [Bool.or_eq_false_iff] at h
    have hx0 : eP x ≠ 0 := fun e => by simp [e] at h
    have hy0 : eP y ≠ 0 := fun e => by simp [e] at h
    rcases hx with hx | hx
    · exact absurd hx hx0
    rcases hy with hy | hy
    · exact absurd hy hy0
    apply redE_ok
    push_cast
    have px : (0 : ℝ) ≤ (eP x : ℝ) := Nat.cast_nonneg _
    have qy : (0 : ℝ) ≤ (eQ y : ℝ) := Nat.cast_nonneg _
    calc z a * ((eQ x : ℝ) * (eQ y : ℝ)) = (z a * (eQ x : ℝ)) * (eQ y : ℝ) := by ring
      _ ≤ ((eP x : ℝ) * z b) * (eQ y : ℝ) := mul_le_mul_of_nonneg_right hx qy
      _ = (eP x : ℝ) * (z b * (eQ y : ℝ)) := by ring
      _ ≤ (eP x : ℝ) * ((eP y : ℝ) * z c) := mul_le_mul_of_nonneg_left hy px
      _ = (eP x : ℝ) * (eP y : ℝ) * z c := by ring
  · simp only [cond_true]; exact okE_noB z a c

/-! ## validity of packed matrices -/

def Valid (M : Mat) (z : ℕ → ℝ) : Prop := ∀ k, k < 64 → okE z (k / 8) (k % 8) (dig M k)

theorem ent_ok {M : Mat} {z : ℕ → ℝ} (hV : Valid M z) {a b : ℕ} (ha : a < 8) (hb : b < 8) :
    okE z a b (ent M a b) := by
  have := hV (8 * a + b) (by omega)
  have e1 : (8 * a + b) / 8 = a := by omega
  have e2 : (8 * a + b) % 8 = b := by omega
  rw [e1, e2] at this
  exact this

theorem valid_setd {M : Mat} {z : ℕ → ℝ} (hV : Valid M z) (k v : ℕ) (hv : v < TT)
    (hok : k < 64 → okE z (k / 8) (k % 8) v) : Valid (setd M k v) z := by
  intro j hj
  rw [dig_setd M k v hv j]
  by_cases h : j = k
  · subst h; simp only [if_true]; exact hok hj
  · simp only [h, if_false]; exact hV j hj

theorem valid_applyIdx {Mo : Mat} {z : ℕ → ℝ} (hMo : Valid Mo z) {i j : ℕ} (hi : i < 8) (hj : j < 8) {c : ℕ}
    (hc : okE z i j c) :
    ∀ (idx : List ℕ) (M : Mat), Valid M z → Valid (applyIdx Mo i j c M idx) z := by
  intro idx
  induction idx with
  | nil => intro M hM; exact hM
  | cons k ks ih =>
    intro M hM
    simp only [applyIdx]
    apply ih
    apply valid_setd hM k _ (mulE_lt _ _)
    intro hk
    have ha : k / 8 < 8 := by omega
    have hb : k % 8 < 8 := by omega
    exact mulE_ok z (k / 8) j (k % 8) _ _ (mulE_ok z (k / 8) i j _ _ (ent_ok hMo ha hi) hc) (ent_ok hMo hj hb)

theorem valid_ident (z : ℕ → ℝ) : Valid identMat z := by
  have h : ∀ k, k < 64 → dig identMat k = if k / 8 = k % 8 then oneE else noB := by decide +kernel
  intro k hk
  rw [h k hk]
  split_ifs with hkk
  · right
    have : eP oneE = 1 := by unfold eP oneE T; norm_num
    have h2 : eQ oneE = 1 := by unfold eQ oneE T; norm_num
    rw [this, h2, hkk]; simp
  · exact okE_noB z _ _

/-- constraints of a region: `(i, j, p, q, idx)` means `z i * q ≤ p * z j`, with the update indices. -/
abbrev Cons := List (ℕ × ℕ × ℕ × ℕ × List ℕ)

def regionGo : Mat → Cons → Mat
  | M, [] => M
  | M, (i, j, p, q, idx) :: cs => regionGo (applyIdx M i j (redE p q) M idx) cs

def regionMat (cs : Cons) : Mat := regionGo identMat cs

def ConsOK (z : ℕ → ℝ) (cs : Cons) : Prop :=
  ∀ c ∈ cs, c.1 < 8 ∧ c.2.1 < 8 ∧ z c.1 * (c.2.2.2.1 : ℝ) ≤ (c.2.2.1 : ℝ) * z c.2.1

theorem regionGo_valid {z : ℕ → ℝ} : ∀ (cs : Cons) (M : Mat), Valid M z → ConsOK z cs → Valid (regionGo M cs) z := by
  intro cs
  induction cs with
  | nil => intro M hM _; exact hM
  | cons c cs ih =>
    intro M hM hc
    obtain ⟨i, j, p, q, idx⟩ := c
    simp only [regionGo]
    have h0 := hc (i, j, p, q, idx) (List.mem_cons_self)
    apply ih
    · exact valid_applyIdx hM h0.1 h0.2.1 (redE_ok z i j p q h0.2.2) idx M hM
    · intro c' hc'; exact hc c' (List.mem_cons_of_mem _ hc')

theorem regionMat_valid {z : ℕ → ℝ} {cs : Cons} (h : ConsOK z cs) : Valid (regionMat cs) z :=
  regionGo_valid cs identMat (valid_ident z) h

end Delta5.N7K4
