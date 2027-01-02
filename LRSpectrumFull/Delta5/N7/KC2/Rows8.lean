import Mathlib
import LRSpectrumFull.Delta5.N7.KC2.Rows7

/-!
# N7.KC2.Rows8: the production reader on a token list of the right length, and the witness fields (KC2_IMPL round 2, 2027-01-02)
-/

namespace KC2
open Delta5.N7acc Delta5.N7acc.Q Delta5.N7acc.M1

lemma readNats_len : ∀ ms : List ℕ, readNats ms.length ms = some (ms, []) := by
  intro ms
  induction ms with
  | nil => rfl
  | cons u ms ih =>
    show readNats (ms.length + 1) (u :: ms) = _
    simp only [readNats, ih]

lemma readSigned_len' (ms : List ℕ) : readSigned ms.length ms = some (ms.map zz, []) := by
  have := readSigned_of_readNats ms.length ms ms [] (readNats_len ms)
  exact this.1

lemma lowsSem_getD (H : Hdr) (nv sN jN : ℕ) : ∀ (ms : List ℤ) (t0 i : ℕ), i < ms.length →
    (lowsSem H nv sN jN ms t0).getD i [] = lowRow H nv sN jN (t0 + i) (ms.getD i 0) := by
  intro ms
  induction ms with
  | nil => intro t0 i hi; simp at hi
  | cons m ms ih =>
    intro t0 i hi
    cases i with
    | zero => simp [lowsSem]
    | succ i =>
      simp only [lowsSem, List.getD_cons_succ]
      rw [ih (t0 + 1) i (by simpa using hi)]
      congr 1
      omega

lemma upsSem_getD (H : Hdr) (nv sN jN : ℕ) : ∀ (ms : List ℤ) (t0 i : ℕ), i < ms.length →
    (upsSem H nv sN jN ms t0).getD i [] = upRow H nv sN jN (t0 + i) (ms.getD i 0) := by
  intro ms
  induction ms with
  | nil => intro t0 i hi; simp at hi
  | cons m ms ih =>
    intro t0 i hi
    cases i with
    | zero => simp [upsSem]
    | succ i =>
      simp only [upsSem, List.getD_cons_succ]
      rw [ih (t0 + 1) i (by simpa using hi)]
      congr 1
      omega

/-- the fields of the kind-0 witness for a window `(j, a, b)` -/
lemma k0_fields (H : Hdr) (bid k w : ℕ) (ms : List ℕ) (hms : ms.length = k) (j a b : ℤ) (jN : ℕ)
    (hwin : H.wins[w]? = some (j, a, b)) (hj : j = (jN : ℤ)) (sN : ℕ) (hsc : H.sc = (sN : ℤ)) :
    k0 H bid k w (ms.map zz) = some
      { val := (jvSem H bid k).2,
        lows := ent H.nv [(0, a)] :: lowsSem H H.nv sN jN (ms.map zz) 0,
        ups := ent H.nv [(0, b)] :: upsSem H H.nv sN jN (ms.map zz) 0,
        jf := (jvSem H bid k).1, jz := (jvSem H bid k).1.all (· == 0) } := by
  rw [k0_unfold, hwin]
  simp only []
  have hl : (ms.map zz).length = k := by simpa using hms
  rw [← zip_low H H.nv sN jN hsc j hj (ms.map zz) 0, ← zip_up H H.nv sN jN hsc j hj (ms.map zz) 0, hl]

end KC2
