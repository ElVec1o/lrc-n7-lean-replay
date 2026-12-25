import LRSpectrumFull.Delta5.K5.PFSound4
import LRSpectrumFull.Delta5.Plan.All.Final

/-!
# K5.Assembly: `Plan.All.CaseKs 5` from the box theorems (LEAN_K5B, 2026-12-26)

Everything here is proved.  The data-dependent inputs are hypotheses of `CaseKs5_of_data`:

* `hz`    : the seven zg slab box theorems `BoxStmt (slabCons lo hi)`, `lo = 9..15` (one `Packed.box_hit` each);
* `h89`   : the four `[8,9]` boxes split on `z_4` (`z4cons`, `z4inf`);
* PF `[16,32]`: table `tbl16` (`StD 9 4` for each list: St layer), tile boxes `xs16` (178 tiles, each
  `BoxStmt (xcons x)` from zg tiles via `Packed.box_hit` or zf5 tiles via `K5.CLeaf`), token list `toks16`, and
  the kernel fact `pfChk tbl16 xs16 root1632 toks16 = true`;
* PF `[32, ∞)`: the same with `root32`, tiles `xa00`, `xa01`.
-/

open CoveringAtInfinity

namespace Delta5.Plan.K5

open Delta5.N7K4 (Hit)

/-! ## X boxes from box theorems -/

/-- the region list of a box `z_1 ∈ [l1,h1], z_2 ∈ [l2,h2], z_3 ∈ [c0,c1]`, sorted (as `reg/tG_*.txt`) -/
def xcons (x : XBox) : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0,1,1,1), (1,2,1,1), (2,3,1,1), (3,4,1,1), (4,5,1,1), (5,6,1,1), (6,7,1,1),
   (0,1,x.1.2,x.1.1), (1,0,x.2.1.1,x.2.1.2), (0,2,x.2.2.1.2,x.2.2.1.1), (2,0,x.2.2.2.1.1,x.2.2.2.1.2),
   (0,3,x.2.2.2.2.1.2,x.2.2.2.2.1.1), (3,0,x.2.2.2.2.2.1,x.2.2.2.2.2.2)]

lemma lower_of_qv {a : Q} (ha : 0 < a.2) {y : ℝ} (h : qv a ≤ y) : (1:ℝ) * (a.1:ℝ) ≤ (a.2:ℝ) * y := by
  have ha' : (0:ℝ) < a.2 := by exact_mod_cast ha
  unfold qv at h
  rw [div_le_iff₀ ha'] at h
  linarith

lemma upper_of_qv {a : Q} (ha : 0 < a.2) {y : ℝ} (h : y ≤ qv a) : y * (a.2:ℝ) ≤ (a.1:ℝ) * 1 := by
  have ha' : (0:ℝ) < a.2 := by exact_mod_cast ha
  unfold qv at h
  rw [le_div_iff₀ ha'] at h
  linarith

theorem xbox_of_box (x : XBox) (hx : WfX x) (h : BoxStmt (xcons x)) : XBoxSem x := by
  intro u h0 h1 h12 h23 h34 h45 h56 h67 a1 a2 a3 a4 a5 a6
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hx
  have hpos : ∀ k, k ≤ 7 → 0 < u k := by
    intro k hk
    interval_cases k <;> linarith
  refine h u h0 hpos ?_
  intro c hc
  simp only [xcons, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [h0, Nat.cast_one, mul_one, one_mul]; linarith
  · simp only [Nat.cast_one, mul_one, one_mul]; linarith
  · simp only [Nat.cast_one, mul_one, one_mul]; linarith
  · simp only [Nat.cast_one, mul_one, one_mul]; linarith
  · simp only [Nat.cast_one, mul_one, one_mul]; linarith
  · simp only [Nat.cast_one, mul_one, one_mul]; linarith
  · simp only [Nat.cast_one, mul_one, one_mul]; linarith
  · simp only [h0]; exact lower_of_qv w1 a1
  · simp only [h0]; exact upper_of_qv w2 a2
  · simp only [h0]; exact lower_of_qv w3 a3
  · simp only [h0]; exact upper_of_qv w4 a4
  · simp only [h0]; exact lower_of_qv w5 a5
  · simp only [h0]; exact upper_of_qv w6 a6

/-! ## the slab `[8,9]` from its four `z_4` boxes -/

def z4cons (lo hi : ℕ) : List (ℕ × ℕ × ℕ × ℕ) := slabCons 8 9 ++ [(0, 4, 1, lo), (4, 0, hi, 1)]
def z4inf (lo : ℕ) : List (ℕ × ℕ × ℕ × ℕ) := slabCons 8 9 ++ [(0, 4, 1, lo)]

theorem slab89_of_boxes (h1 : BoxStmt (z4cons 8 9)) (h2 : BoxStmt (z4cons 9 17)) (h3 : BoxStmt (z4cons 17 64))
    (h4 : BoxStmt (z4inf 64)) : K5Slab 8 9 := by
  intro u h0 a1 a12 a23 a34 a45 a56 a67 c2 hlo hhi
  push_cast at hlo hhi
  have hpos : ∀ k, k ≤ 7 → 0 < u k := by
    intro k hk
    interval_cases k <;> linarith
  have hbase : Delta5.Packed.ConsP u (slabCons 8 9) := by
    intro c hc
    simp only [slabCons, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [h0, Nat.cast_one, Nat.cast_ofNat, mul_one, one_mul] <;> linarith
  have ext : ∀ (extra : List (ℕ × ℕ × ℕ × ℕ)), (∀ c ∈ extra, u c.1 * (c.2.2.2 : ℝ) ≤ (c.2.2.1 : ℝ) * u c.2.1) →
      Delta5.Packed.ConsP u (slabCons 8 9 ++ extra) := by
    intro extra he c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact hbase c hc
    · exact he c hc
  by_cases b1 : u 4 ≤ 9
  · refine h1 u h0 hpos (ext _ ?_)
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp only [h0, Nat.cast_one, Nat.cast_ofNat, mul_one, one_mul] <;> linarith
  by_cases b2 : u 4 ≤ 17
  · refine h2 u h0 hpos (ext _ ?_)
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp only [h0, Nat.cast_one, Nat.cast_ofNat, mul_one, one_mul] <;> linarith
  by_cases b3 : u 4 ≤ 64
  · refine h3 u h0 hpos (ext _ ?_)
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp only [h0, Nat.cast_one, Nat.cast_ofNat, mul_one, one_mul] <;> linarith
  · refine h4 u h0 hpos (ext _ ?_)
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl <;> simp only [h0, Nat.cast_one, Nat.cast_ofNat, mul_one, one_mul] <;> linarith

/-! ## the bounded PF root `z_3 ∈ [16, 32]` -/

def root1632 : Node := ⟨(1, 1), (8, 1), (1, 1), (8, 1), (16, 1), some (32, 1), false⟩

theorem wf_root1632 : WfNode root1632 := by
  refine ⟨by simp [WfQ, root1632], by simp [WfQ, root1632], by simp [WfQ, root1632], by simp [WfQ, root1632],
    by simp [WfQ, root1632], fun c hc => ?_⟩
  simp only [root1632, Option.some.injEq] at hc
  subst hc; simp [WfQ]

theorem slab1632_of_root (h : NodeSem root1632) : K5Slab 16 32 := by
  intro u h0 h1 h12 h23 h34 h45 h56 h67 h2 hlo hhi
  refine h u ⟨h0, h1, h12, h23, h34, h45, h56, h67, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [root1632, qv] <;> first | linarith | (push_cast at hlo hhi; linarith)

/-! ## the assembly -/

theorem K5Target_iff : K5Target ↔ Delta5.Plan.All.CaseKs 5 := Iff.rfl

/-- **`CaseKs 5` from the box theorems and the two PF certificates.** -/
theorem CaseKs5_of_data
    (hz : ∀ lo ∈ [9, 10, 11, 12, 13, 14, 15], BoxStmt (slabCons lo (lo + 1)))
    (h89 : BoxStmt (z4cons 8 9) ∧ BoxStmt (z4cons 9 17) ∧ BoxStmt (z4cons 17 64) ∧ BoxStmt (z4inf 64))
    (tbl16 : List (List Entry)) (xs16 : List XBox) (toks16 : List ℕ)
    (ht16 : ∀ l ∈ tbl16, StD 9 4 l) (hx16 : ∀ x ∈ xs16, WfX x ∧ BoxStmt (xcons x))
    (hc16 : pfChk tbl16 xs16 root1632 toks16 = true)
    (tbl32 : List (List Entry)) (xs32 : List XBox) (toks32 : List ℕ)
    (ht32 : ∀ l ∈ tbl32, StD 9 4 l) (hx32 : ∀ x ∈ xs32, WfX x ∧ BoxStmt (xcons x))
    (hc32 : pfChk tbl32 xs32 root32 toks32 = true) :
    Delta5.Plan.All.CaseKs 5 := by
  refine K5_of_slabs ⟨?_, ?_⟩
  · intro p hp
    simp only [slabPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact slab89_of_boxes h89.1 h89.2.1 h89.2.2.1 h89.2.2.2
    · exact slab_of_box 9 10 (hz 9 (by simp))
    · exact slab_of_box 10 11 (hz 10 (by simp))
    · exact slab_of_box 11 12 (hz 11 (by simp))
    · exact slab_of_box 12 13 (hz 12 (by simp))
    · exact slab_of_box 13 14 (hz 13 (by simp))
    · exact slab_of_box 14 15 (hz 14 (by simp))
    · exact slab_of_box 15 16 (hz 15 (by simp))
    · exact slab1632_of_root (pfChk_sound tbl16 xs16 ht16
        (fun x hx => ⟨(hx16 x hx).1, xbox_of_box x (hx16 x hx).1 (hx16 x hx).2⟩) root1632 toks16 wf_root1632 hc16)
  · exact slabInf_of_PF2 tbl32 xs32 toks32 ht32
      (fun x hx => ⟨(hx32 x hx).1, xbox_of_box x (hx32 x hx).1 (hx32 x hx).2⟩) hc32

end Delta5.Plan.K5

#print axioms Delta5.Plan.K5.CaseKs5_of_data
