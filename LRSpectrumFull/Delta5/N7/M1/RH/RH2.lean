import Mathlib
import LRSpectrumFull.Delta5.N7.M1.RH.RH1

/-!
# N7.M1.RH.RH2: the verified witness dictionary (RH_DICT, 2026-12-27, Sonnet 5.5)

P2 of OPUS_READER/DESIGN.md.  The walker reads, in place of a witness group `1 kind bid k w m_1..m_k`, the single
token `j`; the facet table and facet count of witness `j` are looked up in a Braun tree `DTW`.  Every entry is checked
once, with the verified reader `readWitQ3V`, by the closed Bool `DTW.chk`.  Soundness (`rdSoundW_dict`) needs only
`rdSoundV_readWitQ3V`: `RdSoundW` is the existential reader hypothesis of `walk_loop_soundRH`.

* `DTW`: Braun tree; an entry holds the witness tokens `wt` (used only by the check), the SALTED table
  `S = FT * 2^64 + salt` (the salt makes the low 64 bits of every dictionary literal distinct, DESIGN rule S) and `n`.
* `rdDict D`: reader, token `j`, returns `(S >> 64, n, rest)`.
* `entChk`, `DTW.chk`: one-time verification of the entries.
* `chunk_closedRHD`, `st7R_of_chunkRHD`: hand-off, dictionary reader, `hD` as one closed Bool.
-/

namespace Delta5.N7acc.M1
open Delta5.N7acc Delta5.N7acc.Q

inductive DTW where
  | lf : DTW
  | nd (l : DTW) (wt : List ℕ) (S n : ℕ) (r : DTW) : DTW

/-- Braun-tree index lookup (root = 0; odd j goes left with j/2; even j > 0 goes right with j/2 - 1) -/
def DTW.look : DTW → ℕ → Option (ℕ × ℕ)
  | .lf, _ => none
  | .nd l _ S n r, j =>
    bif Nat.beq j 0 then some (S, n)
    else bif Nat.beq (Nat.mod j 2) 1 then DTW.look l (Nat.div j 2)
    else DTW.look r (Nat.sub (Nat.div j 2) 1)

/-- the dictionary reader: token `j`, entry `(S, n)`, facet table `S >> 64` (the low 64 bits are the salt) -/
def rdDict (D : DTW) : List ℕ → Option (ℕ × ℕ × List ℕ)
  | [] => none
  | j :: ts =>
    match DTW.look D j with
    | some (S, n) => some (Nat.shiftRight S 64, n, ts)
    | none => none

/-- one entry, checked once with the verified reader (the rest of the witness tokens is irrelevant) -/
def entChk (H : Hdr) (U : List ℕ) (p : Par) (wt : List ℕ) (S n : ℕ) : Bool :=
  match readWitQ3V H U p wt with
  | some (FT, n', _) => Nat.beq FT (Nat.shiftRight S 64) && Nat.beq n n'
  | none => false

def DTW.chk (H : Hdr) (U : List ℕ) (p : Par) : DTW → Bool
  | .lf => true
  | .nd l wt S n r => entChk H U p wt S n && DTW.chk H U p l && DTW.chk H U p r

theorem DTW.chk_lf (H : Hdr) (U : List ℕ) (p : Par) : DTW.chk H U p .lf = true := rfl

theorem DTW.chk_nd (H : Hdr) (U : List ℕ) (p : Par) (l : DTW) (wt : List ℕ) (S n : ℕ) (r : DTW)
    (he : entChk H U p wt S n = true) (hl : DTW.chk H U p l = true) (hr : DTW.chk H U p r = true) :
    DTW.chk H U p (.nd l wt S n r) = true := by
  unfold DTW.chk
  simp [he, hl, hr]

/-- an entry is sound: its table encodes a guarded witness table -/
def EntOK (H : Hdr) (U : List ℕ) (p : Par) (S n : ℕ) : Prop :=
  ∃ fs, LeafV H U fs ∧ FTok p (Nat.shiftRight S 64) n fs

def DTW.All (P : ℕ → ℕ → Prop) : DTW → Prop
  | .lf => True
  | .nd l _ S n r => P S n ∧ DTW.All P l ∧ DTW.All P r

theorem entOK_of_chk (H : Hdr) (U : List ℕ) (p : Par) (hp : PF p) (wt : List ℕ) (S n : ℕ)
    (h : entChk H U p wt S n = true) : EntOK H U p S n := by
  unfold entChk at h
  cases hr : readWitQ3V H U p wt with
  | none => rw [hr] at h; simp at h
  | some r =>
    obtain ⟨FT, n', ts'⟩ := r
    rw [hr] at h
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨wt', hv, hft⟩ := rdSoundV_readWitQ3V H U p hp wt FT n' ts' hr
    refine ⟨wt'.fs H.nv, ⟨wt, wt', ts', hv, rfl⟩, ?_⟩
    rw [← h1, h2]
    exact hft

theorem DTW.all_of_chk (H : Hdr) (U : List ℕ) (p : Par) (hp : PF p) :
    ∀ t : DTW, DTW.chk H U p t = true → t.All (EntOK H U p)
  | .lf, _ => by simp [DTW.All]
  | .nd l wt S n r, h => by
    unfold DTW.chk at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨he, hl⟩, hr⟩ := h
    exact ⟨entOK_of_chk H U p hp wt S n he, DTW.all_of_chk H U p hp l hl,
      DTW.all_of_chk H U p hp r hr⟩

theorem DTW.look_all (P : ℕ → ℕ → Prop) :
    ∀ (t : DTW) (j S n : ℕ), t.All P → DTW.look t j = some (S, n) → P S n
  | .lf, j, S, n, _, h => by simp [DTW.look] at h
  | .nd l wt S0 n0 r, j, S, n, ⟨h0, hl, hr⟩, h => by
    unfold DTW.look at h
    cases hj : Nat.beq j 0 with
    | true =>
      rw [hj] at h
      simp only [cond_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact h0
    | false =>
      rw [hj] at h
      simp only [cond_false] at h
      cases hm : Nat.beq (Nat.mod j 2) 1 with
      | true =>
        rw [hm] at h
        simp only [cond_true] at h
        exact DTW.look_all P l _ S n hl h
      | false =>
        rw [hm] at h
        simp only [cond_false] at h
        exact DTW.look_all P r _ S n hr h

theorem rdSoundW_dict (H : Hdr) (U : List ℕ) (p : Par) (D : DTW) (hD : D.All (EntOK H U p)) :
    RdSoundW H U p (rdDict D) := by
  intro ts FT nfs ts' h
  cases ts with
  | nil => simp [rdDict] at h
  | cons j ts1 =>
    unfold rdDict at h
    simp only [] at h
    cases hl : DTW.look D j with
    | none => rw [hl] at h; simp at h
    | some r =>
      obtain ⟨S, n⟩ := r
      rw [hl] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact DTW.look_all _ D j S n hD hl

/-- the chunk theorem with the dictionary reader; the dictionary hypothesis is one closed Bool -/
theorem chunk_closedRHD (H : Hdr) (hH : HdrOK H) (U : List ℕ) (hC : CascOKOn H U) (p : Par) (hp : PF p)
    (hL : p.L = H.nv + 1) (D : DTW) (hD : DTW.chk H U p D = true) (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ)
    (hs : List ℕ) (h : runChunkRHB (rdDict D) p fuel toks T0 n0 hs = true)
    (hch : ∀ T ∈ hs, Good p (GoalW H) T) : Good p (GoalW H) T0 :=
  chunk_closedRH H hH U hC p hp hL (rdDict D)
    (rdSoundW_dict H U p D (DTW.all_of_chk H U p hp D hD)) fuel toks T0 n0 hs
    (runChunkRHB_sound _ p fuel toks T0 n0 hs h) hch

/-- hand-off to `st7R_of_root` with the dictionary reader -/
theorem st7R_of_chunkRHD (H : Hdr) (hH : HdrOK H) (U : List ℕ) (hC : CascOKOn H U) (hn : H.n = 7)
    (hnv : H.nv = 2 * (H.n - 1)) (p : Par) (hp : PF p) (hL : p.L = H.nv + 1)
    (D : DTW) (hD : DTW.chk H U p D = true)
    (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) (hroot : rootOKB H [row531 H] p T0 n0 = true)
    (h : runChunkRHB (rdDict D) p fuel toks T0 n0 [] = true)
    (l : List (ℕ × ℤ)) (hw : H.wins = winsOf l) : Delta5.K7.St7R l :=
  st7R_of_root H hn hnv p hp hL T0 n0 hroot
    (chunk_closedRHD H hH U hC p hp hL D hD fuel toks T0 n0 [] h (by intro T hT; simp at hT)) l hw

/-- `st_of_root` hand-off with the dictionary reader (any `n`) -/
theorem st_of_chunkRHD (H : Hdr) (hH : HdrOK H) (U : List ℕ) (hC : CascOKOn H U)
    (hnv : H.nv = 2 * (H.n - 1)) (p : Par) (hp : PF p) (hL : p.L = H.nv + 1)
    (D : DTW) (hD : DTW.chk H U p D = true)
    (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) (hroot : rootOKB H [] p T0 n0 = true)
    (h : runChunkRHB (rdDict D) p fuel toks T0 n0 [] = true)
    (l : List (ℕ × ℤ)) (hw : H.wins = winsOf l) : Delta5.K7.St H.n l :=
  st_of_root H hnv p hp hL T0 n0 hroot
    (chunk_closedRHD H hH U hC p hp hL D hD fuel toks T0 n0 [] h (by intro T hT; simp at hT)) l hw

end Delta5.N7acc.M1

#print axioms Delta5.N7acc.M1.rdSoundW_dict
#print axioms Delta5.N7acc.M1.chunk_closedRHD
#print axioms Delta5.N7acc.M1.st7R_of_chunkRHD
#print axioms Delta5.N7acc.M1.st_of_chunkRHD
