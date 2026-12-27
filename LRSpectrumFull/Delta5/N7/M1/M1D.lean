import Mathlib
import LRSpectrumFull.Delta5.N7.M1.M1C
import LRSpectrumFull.Delta5.N7.M1.Walk
import LRSpectrumFull.Delta5.N7.WLeafHdr
import LRSpectrumFull.Delta5.N7.WLeafP3Hdr
import LRSpectrumFull.Delta5.N7.WLeafRHdr
import LRSpectrumFull.Delta5.K7.Tiles

/-!
# N7.M1.M1D: chunk closure and the statements (LEAN_M1, 2026-12-27, Sonnet 5.5)

NOT COMPILED.
* `chunk_closed`: a chunk `runChunkH ... = some hs` whose hole cells are all `Good` makes its start cell `Good`.
* `st_of_root`: root table check + `Good p (GoalW H) T0`  =>  `Delta5.K7.St H.n l`  (`H.wins = winsOf l`).
* `st7R_of_root`: same with the extra root row `531 rho_2 >= 45`  =>  `Delta5.K7.St7R l`  (`H.n = 7`).
Cascade facts enter only as the hypothesis `CascOKOn H U` of `chunk_closed`.
-/

open CoveringAtInfinity Set

namespace Delta5.N7acc.M1
open Delta5.N7acc Delta5.N7acc.Q
open RiffordN5 (nd_add_int)

/-! ## chunks -/

/-- `Good p Goal T`: every box point of the cell `T` satisfies `Goal` -/
def Good (p : Par) (Goal : (ℕ → ℝ) → Prop) (T : ℕ) : Prop :=
  ∀ x : ℕ → ℝ, Box x → CellT p T x → Goal x

/-- a checked chunk whose holes are good is good -/
theorem chunk_closed (H : Hdr) (hH : HdrOK H) (U : List ℕ) (hC : CascOKOn H U) (p : Par) (hp : PF p)
    (hL : p.L = H.nv + 1) (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) (hs : List ℕ)
    (h : runChunkH (readWitQ3V H U p) p fuel toks T0 n0 = some hs)
    (hch : ∀ T ∈ hs, Good p (GoalW H) T) : Good p (GoalW H) T0 := by
  have hsem := runChunkH_sound H U p hp _ (rdSoundV_readWitQ3V H U p hp) fuel toks T0 n0 hs h
  intro x hx hc
  rcases hsem x hx hc with ⟨fs, hl, hf⟩ | ⟨T', hT', hc'⟩
  · have hnv : p.L - 1 = H.nv := by omega
    rw [hnv] at hf
    exact leaf_link H hH U hC fs hl x hf
  · exact hch T' hT' x hx hc'

/-! ## the point encoding -/

/-- `x` for a point `(v, X)` of `m = n - 1` runners: `rho_i = 1 / v_i`, `y_i = fract(X_i) / v_i` -/
noncomputable def encW (m : ℕ) (v X : Fin m → ℝ) : ℕ → ℝ := fun t =>
  if h : t < m then 1 / v ⟨t, h⟩
  else if h2 : t - m < m then Int.fract (X ⟨t - m, h2⟩) / v ⟨t - m, h2⟩
  else 0

theorem encW_rho (m : ℕ) (v X : Fin m → ℝ) (i : Fin m) : encW m v X i.1 = 1 / v i := by
  unfold encW
  rw [dif_pos i.2]

theorem encW_y (m : ℕ) (v X : Fin m → ℝ) (i : Fin m) : encW m v X (m + i.1) = Int.fract (X i) / v i := by
  unfold encW
  rw [dif_neg (by omega), dif_pos (by omega)]
  have e : (⟨m + i.1 - m, by omega⟩ : Fin m) = i := Fin.ext (by simp)
  rw [e]

theorem encW_big (m : ℕ) (v X : Fin m → ℝ) (t : ℕ) (h : 2 * m ≤ t) : encW m v X t = 0 := by
  unfold encW
  rw [dif_neg (by omega), dif_neg (by omega)]

theorem domW_encW (H : Hdr) (m : ℕ) (hm : m = H.n - 1) (v X : Fin m → ℝ) (h1 : ∀ i, 1 ≤ v i)
    (hmono : Monotone v) : DomW H (encW m v X) := by
  have hv : ∀ i, 0 < v i := fun i => lt_of_lt_of_le one_pos (h1 i)
  refine ⟨?_, ?_, ?_⟩
  · intro t
    by_cases ha : t < m
    · have e := encW_rho m v X ⟨t, ha⟩
      simp only at e
      rw [e]
      have := h1 ⟨t, ha⟩
      have := hv ⟨t, ha⟩
      constructor
      · positivity
      · rw [div_le_one (hv _)]; exact h1 _
    · by_cases hb : t < 2 * m
      · have e := encW_y m v X ⟨t - m, by omega⟩
        simp only at e
        rw [show m + (t - m) = t by omega] at e
        rw [e]
        have h0 := Int.fract_nonneg (X ⟨t - m, by omega⟩)
        have h2 := Int.fract_lt_one (X ⟨t - m, by omega⟩)
        have := hv ⟨t - m, by omega⟩
        have h3 := h1 ⟨t - m, by omega⟩
        constructor
        · positivity
        · rw [div_le_one this]; linarith
      · rw [encW_big m v X t (by omega)]
        constructor <;> norm_num
  · intro i hi hin
    have e := encW_rho m v X ⟨i - 2, by omega⟩
    simp only at e
    rw [e]
    have := hv ⟨i - 2, by omega⟩
    positivity
  · intro i hi hin
    have e1 := encW_rho m v X ⟨i - 1, by omega⟩
    have e2 := encW_rho m v X ⟨i - 2, by omega⟩
    simp only at e1 e2
    rw [e1, e2]
    have a := hv ⟨i - 1, by omega⟩
    have b := hv ⟨i - 2, by omega⟩
    have hle : v ⟨i - 2, by omega⟩ ≤ v ⟨i - 1, by omega⟩ := hmono (by simp only [Fin.mk_le_mk]; omega)
    exact one_div_le_one_div_of_le b hle

/-! ## root rows -/

def lin1 (nv a : ℕ) (c : ℤ) : Row := mk nv fun t => if t = a then c else 0

/-- the rows `9 x_v >= 0`, `9 - 9 x_v >= 0`, `x_i >= x_{i+1}` (rho sorted), `rho_i >= y_i` -/
def baseRowsW (H : Hdr) : List Row :=
  ((List.range H.nv).flatMap fun v =>
    [mk H.nv fun t => if t = v + 1 then 9 else 0,
     mk H.nv fun t => (if t = 0 then 9 else 0) - (if t = v + 1 then 9 else 0)]) ++
  ((List.range (H.n - 2)).map fun i =>
    mk H.nv fun t => (if t = i + 1 then 9 else 0) - (if t = i + 2 then 9 else 0)) ++
  ((List.range (H.n - 1)).map fun i =>
    mk H.nv fun t => (if t = i + 1 then 9 else 0) - (if t = H.n - 1 + i + 1 then 9 else 0))

/-- the extra root row `531 rho_2 >= 45` -/
def row531 (H : Hdr) : Row := mk H.nv fun t => (if t = 0 then -45 else 0) + (if t = 1 then 531 else 0)

/-- root check: the table is well formed and every row of it is a base row or an extra row -/
def rootOKB (H : Hdr) (extra : List Row) (p : Par) (T0 n0 : ℕ) : Bool :=
  tableOKQ p T0 n0 && (rowsOf p T0 n0).all fun r => decide (r ∈ baseRowsW H ++ extra)

theorem single_eval (nv q : ℕ) (c : ℤ) (hq : q ≤ nv) (x : ℕ → ℝ) :
    evalRow nv (mk nv fun t => if t = q then c else 0) x = if q = 0 then (c : ℝ) else (c : ℝ) * x (q - 1) := by
  rw [eval_mk]
  exact lin_single' nv q c hq x

theorem diff_eval (nv a b : ℕ) (c d : ℤ) (ha : a ≤ nv) (hb : b ≤ nv) (x : ℕ → ℝ) :
    evalRow nv (mk nv fun t => (if t = a then c else 0) - (if t = b then d else 0)) x =
      (if a = 0 then (c : ℝ) else (c : ℝ) * x (a - 1)) - (if b = 0 then (d : ℝ) else (d : ℝ) * x (b - 1)) := by
  rw [eval_mk, lin_sub, lin_single' nv a c ha x, lin_single' nv b d hb x]

theorem baseRows_hold (H : Hdr) (hnv : H.nv = 2 * (H.n - 1)) (m : ℕ) (hm : m = H.n - 1) (v X : Fin m → ℝ)
    (h1 : ∀ i, 1 ≤ v i) (hmono : Monotone v) (r : Row) (hr : r ∈ baseRowsW H) :
    0 ≤ evalRow H.nv r (encW m v X) := by
  have hdom := domW_encW H m hm v X h1 hmono
  unfold baseRowsW at hr
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with (⟨vv, hvv, hr⟩ | ⟨i, hi, hr⟩) | ⟨i, hi, hr⟩
  · have hb := hdom.1 vv
    rcases hr with rfl | rfl
    · rw [single_eval H.nv (vv + 1) 9 (by omega), show vv + 1 - 1 = vv by omega]
      simp
      linarith [hb.1]
    · rw [diff_eval H.nv 0 (vv + 1) 9 9 (by omega) (by omega), show vv + 1 - 1 = vv by omega]
      simp
      linarith [hb.2]
  · subst hr
    rw [diff_eval H.nv (i + 1) (i + 2) 9 9 (by omega) (by omega), show i + 1 - 1 = i by omega,
      show i + 2 - 1 = i + 1 by omega]
    have h3 := hdom.2.2 (i + 2) (by omega) (by omega)
    rw [show i + 2 - 1 = i + 1 by omega, show i + 2 - 2 = i by omega] at h3
    simp
    linarith
  · subst hr
    rw [diff_eval H.nv (i + 1) (H.n - 1 + i + 1) 9 9 (by omega) (by omega), show i + 1 - 1 = i by omega,
      show H.n - 1 + i + 1 - 1 = m + i by omega]
    have hi' : i < m := by omega
    have a := encW_rho m v X ⟨i, hi'⟩
    have b := encW_y m v X ⟨i, hi'⟩
    simp only at a b
    rw [a, b]
    have h0 := Int.fract_lt_one (X ⟨i, hi'⟩)
    have hp := lt_of_lt_of_le one_pos (h1 ⟨i, hi'⟩)
    have : Int.fract (X ⟨i, hi'⟩) / v ⟨i, hi'⟩ ≤ 1 / v ⟨i, hi'⟩ :=
      div_le_div_of_nonneg_right h0.le hp.le
    simp
    simpa [one_div] using this

theorem cellT_encW (H : Hdr) (hnv : H.nv = 2 * (H.n - 1)) (m : ℕ) (hm : m = H.n - 1) (p : Par) (hp : PF p)
    (hL : p.L = H.nv + 1) (extra : List Row) (T0 n0 : ℕ) (hroot : rootOKB H extra p T0 n0 = true)
    (v X : Fin m → ℝ) (h1 : ∀ i, 1 ≤ v i) (hmono : Monotone v)
    (hex : ∀ r ∈ extra, 0 ≤ evalRow H.nv r (encW m v X)) : CellT p T0 (encW m v X) := by
  unfold rootOKB at hroot
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hroot
  obtain ⟨htab, hrows⟩ := hroot
  rw [cellT_iff_rows p hp T0 n0 htab]
  intro r hr
  have hnv' : p.L - 1 = H.nv := by omega
  rw [hnv']
  rcases List.mem_append.1 (hrows r hr) with hb | he
  · exact baseRows_hold H hnv m hm v X h1 hmono r hb
  · exact hex r he

/-! ## the statements -/

/-- the window list of `H` is the statement list `l`: entry `(j, kappa)` is the window `(j, 9 kappa + 1, 9 kappa + 8)` -/
def winsOf (l : List (ℕ × ℤ)) : List (ℤ × ℤ × ℤ) := l.map fun e => ((e.1 : ℤ), 9 * e.2 + 1, 9 * e.2 + 8)

theorem conclude_St (H : Hdr) (l : List (ℕ × ℤ)) (hw : H.wins = winsOf l) (m : ℕ) (hm : m = H.n - 1)
    (v X : Fin m → ℝ) (h1 : ∀ i, 1 ≤ v i) (hg : GoodW H (encW m v X)) :
    ∃ e ∈ l, ∃ τ : ℝ, (e.2 : ℝ) + 1 / 9 ≤ τ ∧ τ ≤ (e.2 : ℝ) + 8 / 9 ∧
      ∀ i : Fin m, 1 / 9 ≤ nd ((e.1 : ℝ) * X i + τ * v i) := by
  obtain ⟨w, hwm, s, hs1, hs2, hall⟩ := hg
  rw [hw] at hwm
  unfold winsOf at hwm
  obtain ⟨e, hel, rfl⟩ := List.mem_map.1 hwm
  refine ⟨e, hel, s, ?_, ?_, fun i => ?_⟩
  · simp only at hs1; push_cast at hs1; linarith
  · simp only at hs2; push_cast at hs2; linarith
  · have hv := lt_of_lt_of_le one_pos (h1 i)
    have key := hall (i.1 + 2) (by omega) (by omega)
    have e1 := encW_rho m v X i
    have e2 := encW_y m v X i
    have i1 : i.1 + 2 - 2 = i.1 := by omega
    have i2 : H.n + (i.1 + 2) - 3 = m + i.1 := by omega
    rw [i1, i2, e1, e2] at key
    simp only [Int.cast_natCast] at key
    have eq : (s + ((e.1 : ℕ) : ℝ) * (Int.fract (X i) / v i)) / (1 / v i) = (e.1 : ℝ) * Int.fract (X i) + s * v i := by
      field_simp
      ring
    rw [eq] at key
    have hX := Int.fract_add_floor (X i)
    have eq2 : (e.1 : ℝ) * X i + s * v i = ((e.1 : ℝ) * Int.fract (X i) + s * v i) + (((e.1 : ℤ) * ⌊X i⌋ : ℤ) : ℝ) := by
      push_cast
      linear_combination (-(e.1 : ℝ)) * hX
    rw [eq2, nd_add_int]
    exact key

/-- **Statement from a root**: root table + good root cell give `St H.n l` -/
theorem st_of_root (H : Hdr) (hnv : H.nv = 2 * (H.n - 1)) (p : Par) (hp : PF p) (hL : p.L = H.nv + 1)
    (T0 n0 : ℕ) (hroot : rootOKB H [] p T0 n0 = true) (hgood : Good p (GoalW H) T0)
    (l : List (ℕ × ℤ)) (hw : H.wins = winsOf l) : Delta5.K7.St H.n l := by
  intro v X h1 hmono
  have hm : H.n - 1 = H.n - 1 := rfl
  have hcell := cellT_encW H hnv (H.n - 1) hm p hp hL [] T0 n0 hroot v X h1 hmono (by simp)
  have hbox := (domW_encW H (H.n - 1) hm v X h1 hmono).1
  have hdom := domW_encW H (H.n - 1) hm v X h1 hmono
  have hg := hgood _ hbox hcell hdom
  exact conclude_St H l hw (H.n - 1) hm v X h1 hg

/-- **The restricted statement** `St7R l`: root with the extra row `531 rho_2 >= 45`, `H.n = 7` -/
theorem st7R_of_root (H : Hdr) (hn : H.n = 7) (hnv : H.nv = 2 * (H.n - 1)) (p : Par) (hp : PF p)
    (hL : p.L = H.nv + 1) (T0 n0 : ℕ) (hroot : rootOKB H [row531 H] p T0 n0 = true)
    (hgood : Good p (GoalW H) T0) (l : List (ℕ × ℤ)) (hw : H.wins = winsOf l) : Delta5.K7.St7R l := by
  intro v X h1 hmono hv0
  have hm : (6 : ℕ) = H.n - 1 := by omega
  have hex : ∀ r ∈ [row531 H], 0 ≤ evalRow H.nv r (encW 6 v X) := by
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    have hev : evalRow H.nv (row531 H) (encW 6 v X) = -45 + 531 * encW 6 v X 0 := by
      unfold row531
      rw [eval_mk, lin_add, lin_single' H.nv 0 (-45) (by omega) _, lin_single' H.nv 1 531 (by omega) _]
      simp
    have a := encW_rho 6 v X 0
    simp only [Fin.val_zero] at a
    have hp0 : 0 < v 0 := lt_of_lt_of_le one_pos (h1 0)
    have key : 45 ≤ 531 * (1 / v 0) := by
      rw [mul_one_div, le_div_iff₀ hp0]
      linarith
    rw [hev, a]
    linarith
  have hcell := cellT_encW H hnv 6 hm p hp hL [row531 H] T0 n0 hroot v X h1 hmono hex
  have hdom := domW_encW H 6 hm v X h1 hmono
  have hg := hgood _ hdom.1 hcell hdom
  exact conclude_St H l hw 6 hm v X h1 hg

/-! ## header sanity -/

theorem hdrOK_St6 : HdrOK hdrSt6 := by unfold hdrSt6; decide
theorem hdrOK_P12345 : HdrOK hdrP12345 := by unfold hdrP12345; decide
theorem hdrOK_F12356 : HdrOK hdrF12356 := by unfold hdrF12356; decide
theorem hdrOK_St7R : HdrOK hdrSt7R := by unfold hdrSt7R; decide

end Delta5.N7acc.M1
