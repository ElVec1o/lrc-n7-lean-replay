import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafRV2

/-!
# N7.WLeafRV3: the packed lists of lower/upper forms, and the zigzag token reader (RDSOUND_R5)
-/

namespace Delta5.N7acc.Q
open Delta5.N7acc

lemma readSigned_of_readNats : ∀ (k : ℕ) (ts ms ts' : List ℕ), readNats k ts = some (ms, ts') →
    readSigned k ts = some (ms.map zz, ts') ∧ ms.length = k := by
  intro k
  induction k with
  | zero =>
    intro ts ms ts' h
    simp only [readNats, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [readSigned]
  | succ k ih =>
    intro ts ms ts' h
    cases ts with
    | nil => simp [readNats] at h
    | cons u ts0 =>
      simp only [readNats] at h
      cases hr : readNats k ts0 with
      | none => rw [hr] at h; simp at h
      | some r =>
        obtain ⟨ms0, ts1⟩ := r
        rw [hr] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, h2⟩ := ih ts0 ms0 ts1 hr
        simp [readSigned, h1, h2]

/-! ### semantic lists with a running index -/

def lowsSem (H : Hdr) (nv sN jN : ℕ) : List ℤ → ℕ → List Row
  | [], _ => []
  | m :: ms, t => lowRow H nv sN jN t m :: lowsSem H nv sN jN ms (t + 1)

def upsSem (H : Hdr) (nv sN jN : ℕ) : List ℤ → ℕ → List Row
  | [], _ => []
  | m :: ms, t => upRow H nv sN jN t m :: upsSem H nv sN jN ms (t + 1)

/-- the packed list of `lowQ` (as in `k0R`) -/
def lowList (H : Hdr) (p : Par) (sc jj : ℕ) (ms : List ℕ) (t0 : ℕ) : List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun u _ ih t => lowQ H p sc jj t u :: ih (Nat.succ t)) ms t0

def upList (H : Hdr) (p : Par) (sc jj : ℕ) (ms : List ℕ) (t0 : ℕ) : List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun u _ ih t => upQ H p sc jj t u :: ih (Nat.succ t)) ms t0

lemma lowList_nil (H : Hdr) (p : Par) (sc jj t0 : ℕ) : lowList H p sc jj [] t0 = [] := rfl
lemma lowList_cons (H : Hdr) (p : Par) (sc jj u t0 : ℕ) (ms : List ℕ) :
    lowList H p sc jj (u :: ms) t0 = lowQ H p sc jj t0 u :: lowList H p sc jj ms (t0 + 1) := rfl
lemma upList_nil (H : Hdr) (p : Par) (sc jj t0 : ℕ) : upList H p sc jj [] t0 = [] := rfl
lemma upList_cons (H : Hdr) (p : Par) (sc jj u t0 : ℕ) (ms : List ℕ) :
    upList H p sc jj (u :: ms) t0 = upQ H p sc jj t0 u :: upList H p sc jj ms (t0 + 1) := rfl

lemma lowList_eq (H : Hdr) (p : Par) (hp : PF p) (nv : ℕ) (hL : p.L = nv + 1) (sN jN : ℕ) (hs : 1 ≤ sN) :
    ∀ (ms : List ℕ) (t0 : ℕ), (∀ u ∈ ms, tokOK p sN jN u = true) → t0 + ms.length < p.L →
      (H.unit = false → H.n + t0 + ms.length ≤ p.L) →
      lowList H p sN (Nat.mul sN jN) ms t0 = (lowsSem H nv sN jN (ms.map zz) t0).map (packQ p) ∧
      ∀ r ∈ lowsSem H nv sN jN (ms.map zz) t0, RowFit p r ∧ ∀ l < p.L, 4 * |cf r l| < (p.beta : ℤ) := by
  intro ms
  induction ms with
  | nil => intro t0 _ _ _; simp [lowList_nil, lowsSem]
  | cons u ms ih =>
    intro t0 hf hlen hy
    simp only [List.length_cons] at hlen hy
    have hu : tokOK p sN jN u = true := hf u (by simp)
    obtain ⟨h1, h2⟩ := ih (t0 + 1) (fun v hv => hf v (by simp [hv])) (by omega) (fun h => by have := hy h; omega)
    rw [List.map_cons, lowsSem, lowList_cons]
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, h1, lowQ_eq H p hp nv hL sN jN t0 u hs (by omega) (fun h => by have := hy h; omega) hu]
    · intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact lowRow_small H p nv hL sN jN t0 u hs hu
      · exact h2 r hr

lemma upList_eq (H : Hdr) (p : Par) (hp : PF p) (nv : ℕ) (hL : p.L = nv + 1) (sN jN : ℕ) (hs : 1 ≤ sN) :
    ∀ (ms : List ℕ) (t0 : ℕ), (∀ u ∈ ms, tokOK p sN jN u = true) → t0 + ms.length < p.L →
      (H.unit = false → H.n + t0 + ms.length ≤ p.L) →
      upList H p sN (Nat.mul sN jN) ms t0 = (upsSem H nv sN jN (ms.map zz) t0).map (packQ p) ∧
      ∀ r ∈ upsSem H nv sN jN (ms.map zz) t0, RowFit p r ∧ ∀ l < p.L, 4 * |cf r l| < (p.beta : ℤ) := by
  intro ms
  induction ms with
  | nil => intro t0 _ _ _; simp [upList_nil, upsSem]
  | cons u ms ih =>
    intro t0 hf hlen hy
    simp only [List.length_cons] at hlen hy
    have hu : tokOK p sN jN u = true := hf u (by simp)
    obtain ⟨h1, h2⟩ := ih (t0 + 1) (fun v hv => hf v (by simp [hv])) (by omega) (fun h => by have := hy h; omega)
    rw [List.map_cons, upsSem, upList_cons]
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, h1, upQ_eq H p hp nv hL sN jN t0 u hs (by omega) (fun h => by have := hy h; omega) hu]
    · intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact upRow_small H p nv hL sN jN t0 u hs hu
      · exact h2 r hr

lemma lowsSem_length (H : Hdr) (nv sN jN : ℕ) : ∀ (ms : List ℤ) (t : ℕ), (lowsSem H nv sN jN ms t).length = ms.length := by
  intro ms; induction ms with
  | nil => intro t; rfl
  | cons m ms ih => intro t; simp [lowsSem, ih]

lemma upsSem_length (H : Hdr) (nv sN jN : ℕ) : ∀ (ms : List ℤ) (t : ℕ), (upsSem H nv sN jN ms t).length = ms.length := by
  intro ms; induction ms with
  | nil => intro t; rfl
  | cons m ms ih => intro t; simp [upsSem, ih]

/-- the zipped form of `k0` equals the indexed recursion -/
lemma zip_low (H : Hdr) (nv sN jN : ℕ) (hsc : H.sc = (sN : ℤ)) (j : ℤ) (hj : j = (jN : ℤ)) :
    ∀ (ms : List ℤ) (t0 : ℕ),
      (((List.range ms.length).map (· + (t0 + 2))).zip ms).map
        (fun p => ent nv ([(rhoI p.1, H.sc * p.2 + 1)] ++ (if H.unit then [] else [(yvI H.n p.1, -H.sc * j)])))
      = lowsSem H nv sN jN ms t0 := by
  intro ms
  induction ms with
  | nil => intro t0; simp [lowsSem]
  | cons m ms ih =>
    intro t0
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.zip_cons_cons, List.map_cons]
    have e : ((List.range ms.length).map ((· + (t0 + 2)) ∘ Nat.succ)) = (List.range ms.length).map (· + ((t0 + 1) + 2)) := by
      apply List.map_congr_left; intro a _; simp [Function.comp]; omega
    rw [e, ih (t0 + 1), lowsSem]
    unfold lowRow
    simp only [zero_add, hsc, hj]

lemma zip_up (H : Hdr) (nv sN jN : ℕ) (hsc : H.sc = (sN : ℤ)) (j : ℤ) (hj : j = (jN : ℤ)) :
    ∀ (ms : List ℤ) (t0 : ℕ),
      (((List.range ms.length).map (· + (t0 + 2))).zip ms).map
        (fun p => ent nv ([(rhoI p.1, H.sc * p.2 + H.sc - 1)] ++ (if H.unit then [] else [(yvI H.n p.1, -H.sc * j)])))
      = upsSem H nv sN jN ms t0 := by
  intro ms
  induction ms with
  | nil => intro t0; simp [upsSem]
  | cons m ms ih =>
    intro t0
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.zip_cons_cons, List.map_cons]
    have e : ((List.range ms.length).map ((· + (t0 + 2)) ∘ Nat.succ)) = (List.range ms.length).map (· + ((t0 + 1) + 2)) := by
      apply List.map_congr_left; intro a _; simp [Function.comp]; omega
    rw [e, ih (t0 + 1), upsSem]
    unfold upRow
    simp only [zero_add, hsc, hj]

end Delta5.N7acc.Q

#print axioms Delta5.N7acc.Q.lowList_eq
#print axioms Delta5.N7acc.Q.upList_eq
#print axioms Delta5.N7acc.Q.zip_low
#print axioms Delta5.N7acc.Q.readSigned_of_readNats
