import LRSpectrumFull.Delta5.K5.St9.SoundF9
import LRSpectrumFull.Delta5.Plan.K5.PF

/-!
# St9 bridge: a checked D = 9 list tree gives `StD 9 (f-1) l` (LEAN_K5B, 2026-12-26)

The port of `RiffordN6C` to level `1/9` (files `Cluster9`, `SoundA9` .. `SoundF9`, kernel checker `CkD9`) ends
in `list_of_cov`.  This file adds the three pieces the K = 5 assembly needs:

* `stD_of_st9`        : `RiffordN6D9.St` is `Plan.K5.StD 9`;
* `st_of_bundle`      : accepted bundle (all slices `chkSlice … = true`) + root rows + the pin table
                        `TabOK` gives `StD 9 (f-1) l`;
* `tabOK_small`       : `TabOK S` is vacuous for `S.n ≤ 4`, so the four small St(4) lists and the six
                        single windows need no pins;
* `tabOK_five`        : for `S.n ≤ 5` the ten pins (the four small lists and the six single windows, all
                        `St 3`) give `TabOK S`;
* `rootOK`            : a Boolean, `decide`-able test of the root-row hypothesis.
-/

open Set

namespace Delta5.Plan.K5

open RiffordN6D9 RiffordN6D9.Ck

/-- the level-`1/9` statement of `RiffordN6D9` is `StD 9` -/
theorem stD_of_st9 {m : ℕ} {l : List (ℕ × ℤ)} (h : RiffordN6D9.St m l) : StD 9 m l := by
  intro w hw X
  obtain ⟨e, he, τ, h1, h2, hg⟩ := h w hw X
  refine ⟨e, he, τ, ?_, ?_, ?_⟩
  · push_cast; linarith
  · push_cast; linarith
  · intro i; push_cast; exact hg i

/-- Boolean test that every row of the root cell is a base row -/
def rootOK (S : Stmt) (c : List (List Int)) : Bool := c.all (fun r => decide (r ∈ baseRows S))

theorem rootOK_sound {S : Stmt} {c : List (List Int)} (h : rootOK S c = true) : ∀ r ∈ c, r ∈ baseRows S := by
  intro r hr
  have := List.all_eq_true.1 h r hr
  exact of_decide_eq_true this

/-- **St soundness at D = 9.** An accepted bundle of the statement `stList f l` gives `StD 9 (f-1) l`. -/
theorem st_of_bundle {f : ℕ} (hf : 2 ≤ f) {l : List (ℕ × ℤ)} (hT : TabOK (stList f l))
    {G : List (List (List Int))} {gme : ℕ} {cells : List (List (List Int))} {ds : List (List ℕ)}
    (hall : AllOk (stList f l) G gme cells 0 ds) (hlen : ds.length = cells.length)
    (hglob : ∀ k c, gme ≤ k → nthO G k = some c → Cov (stList f l) c)
    {c0 : List (List Int)} (h0 : nthO cells 0 = some c0) (hroot : rootOK (stList f l) c0 = true) :
    StD 9 (f - 1) l := by
  have hcov := bundle_sound hT hall hlen hglob 0 c0 h0
  exact stD_of_st9 (st_of_search9 (list_of_cov hf (rootOK_sound hroot) hcov))

/-- statements with at most four runners need no pins -/
theorem tabOK_small (S : Stmt) (hn : S.n ≤ 4) : TabOK S := by
  intro L hL h
  have h4 : ∀ L ∈ table, L.1 = 4 := by decide
  have := h4 L hL
  omega

/-- the ten pins: `St(4; l)` at level `1/9` for the four small lists and the six single windows -/
def Pins10 : Prop := ∀ L ∈ table, RiffordN6D9.St (L.1 - 1) L.2

/-- statements with at most five runners need exactly the ten pins -/
theorem tabOK_five (h : Pins10) (S : Stmt) : TabOK S := fun L hL _ => h L hL

/-- the ten pins from `StD 9 3` of the ten lists (explicit form) -/
theorem pins10_of (h : ∀ L ∈ table, StD 9 (L.1 - 1) L.2) : Pins10 := by
  intro L hL w hw X
  obtain ⟨e, he, τ, h1, h2, hg⟩ := h L hL w hw X
  refine ⟨e, he, τ, ?_, ?_, ?_⟩
  · push_cast at h1; linarith
  · push_cast at h2; linarith
  · intro i; have := hg i; push_cast at this; exact this

end Delta5.Plan.K5

#print axioms Delta5.Plan.K5.st_of_bundle
#print axioms Delta5.Plan.K5.tabOK_small
#print axioms Delta5.Plan.K5.pins10_of
