import LRSpectrumFull.Delta5.Plan.All.Tiling.P1Cols0
import LRSpectrumFull.Delta5.Plan.All.Tiling.P1Cols1
import LRSpectrumFull.Delta5.Plan.All.Tiling.P1Cols2
import LRSpectrumFull.Delta5.Plan.All.Tiling.P1Cols3
import LRSpectrumFull.Delta5.Plan.All.Tiling.P2Cols

/-! Tiling.Final (TILING_CHK 2026-12-26): `p1_tiling`, `p2_tiling` of `Written/Assembly.lean`, same statements, closed membership. No sorry. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
open Delta5.K6

namespace Delta5.Written

theorem strip_P1_0 (w : Fin 7 → ℝ) (h0 : 1 ≤ w 0) (h0' : w 0 < (3/2)) (h1 : 8 ≤ w 1) (h1' : w 1 < 16) (h2 : w 1 ≤ w 2) (h3 : w 2 < 32) :
    ∃ b ∈ p1Boxes, BoxMemT b w := by
  rcases lt_or_ge (w 1) 9 with k0 | k0
  · exact col_P1_16_8 w h0 h0' (by linarith) (by linarith) h2 h3
  · rcases lt_or_ge (w 1) 10 with k1 | k1
    · exact col_P1_16_9 w h0 h0' (by linarith) (by linarith) h2 h3
    · rcases lt_or_ge (w 1) 11 with k2 | k2
      · exact col_P1_16_10 w h0 h0' (by linarith) (by linarith) h2 h3
      · rcases lt_or_ge (w 1) 12 with k3 | k3
        · exact col_P1_16_11 w h0 h0' (by linarith) (by linarith) h2 h3
        · rcases lt_or_ge (w 1) 13 with k4 | k4
          · exact col_P1_16_12 w h0 h0' (by linarith) (by linarith) h2 h3
          · rcases lt_or_ge (w 1) 14 with k5 | k5
            · exact col_P1_16_13 w h0 h0' (by linarith) (by linarith) h2 h3
            · rcases lt_or_ge (w 1) 15 with k6 | k6
              · exact col_P1_16_14 w h0 h0' (by linarith) (by linarith) h2 h3
              · exact col_P1_16_15 w h0 h0' (by linarith) (by linarith) h2 h3

theorem strip_P1_1 (w : Fin 7 → ℝ) (h0 : (3/2) ≤ w 0) (h0' : w 0 < 2) (h1 : 8 ≤ w 1) (h1' : w 1 < 16) (h2 : w 1 ≤ w 2) (h3 : w 2 < 32) :
    ∃ b ∈ p1Boxes, BoxMemT b w := by
  rcases lt_or_ge (w 1) 9 with k0 | k0
  · exact col_P1_24_8 w h0 h0' (by linarith) (by linarith) h2 h3
  · rcases lt_or_ge (w 1) 10 with k1 | k1
    · exact col_P1_24_9 w h0 h0' (by linarith) (by linarith) h2 h3
    · rcases lt_or_ge (w 1) 11 with k2 | k2
      · exact col_P1_24_10 w h0 h0' (by linarith) (by linarith) h2 h3
      · rcases lt_or_ge (w 1) 12 with k3 | k3
        · exact col_P1_24_11 w h0 h0' (by linarith) (by linarith) h2 h3
        · rcases lt_or_ge (w 1) 13 with k4 | k4
          · exact col_P1_24_12 w h0 h0' (by linarith) (by linarith) h2 h3
          · rcases lt_or_ge (w 1) 14 with k5 | k5
            · exact col_P1_24_13 w h0 h0' (by linarith) (by linarith) h2 h3
            · rcases lt_or_ge (w 1) 15 with k6 | k6
              · exact col_P1_24_14 w h0 h0' (by linarith) (by linarith) h2 h3
              · exact col_P1_24_15 w h0 h0' (by linarith) (by linarith) h2 h3

theorem strip_P1_2 (w : Fin 7 → ℝ) (h0 : 2 ≤ w 0) (h0' : w 0 < (5/2)) (h1 : 8 ≤ w 1) (h1' : w 1 < 16) (h2 : w 1 ≤ w 2) (h3 : w 2 < 32) :
    ∃ b ∈ p1Boxes, BoxMemT b w := by
  rcases lt_or_ge (w 1) 9 with k0 | k0
  · exact col_P1_32_8 w h0 h0' (by linarith) (by linarith) h2 h3
  · rcases lt_or_ge (w 1) 10 with k1 | k1
    · exact col_P1_32_9 w h0 h0' (by linarith) (by linarith) h2 h3
    · rcases lt_or_ge (w 1) 11 with k2 | k2
      · exact col_P1_32_10 w h0 h0' (by linarith) (by linarith) h2 h3
      · rcases lt_or_ge (w 1) 12 with k3 | k3
        · exact col_P1_32_11 w h0 h0' (by linarith) (by linarith) h2 h3
        · rcases lt_or_ge (w 1) 13 with k4 | k4
          · exact col_P1_32_12 w h0 h0' (by linarith) (by linarith) h2 h3
          · rcases lt_or_ge (w 1) 14 with k5 | k5
            · exact col_P1_32_13 w h0 h0' (by linarith) (by linarith) h2 h3
            · rcases lt_or_ge (w 1) 15 with k6 | k6
              · exact col_P1_32_14 w h0 h0' (by linarith) (by linarith) h2 h3
              · exact col_P1_32_15 w h0 h0' (by linarith) (by linarith) h2 h3

theorem strip_P1_3 (w : Fin 7 → ℝ) (h0 : (5/2) ≤ w 0) (h0' : w 0 < 3) (h1 : 8 ≤ w 1) (h1' : w 1 < 16) (h2 : w 1 ≤ w 2) (h3 : w 2 < 32) :
    ∃ b ∈ p1Boxes, BoxMemT b w := by
  rcases lt_or_ge (w 1) 9 with k0 | k0
  · exact col_P1_40_8 w h0 h0' (by linarith) (by linarith) h2 h3
  · rcases lt_or_ge (w 1) 10 with k1 | k1
    · exact col_P1_40_9 w h0 h0' (by linarith) (by linarith) h2 h3
    · rcases lt_or_ge (w 1) 11 with k2 | k2
      · exact col_P1_40_10 w h0 h0' (by linarith) (by linarith) h2 h3
      · rcases lt_or_ge (w 1) 12 with k3 | k3
        · exact col_P1_40_11 w h0 h0' (by linarith) (by linarith) h2 h3
        · rcases lt_or_ge (w 1) 13 with k4 | k4
          · exact col_P1_40_12 w h0 h0' (by linarith) (by linarith) h2 h3
          · rcases lt_or_ge (w 1) 14 with k5 | k5
            · exact col_P1_40_13 w h0 h0' (by linarith) (by linarith) h2 h3
            · rcases lt_or_ge (w 1) 15 with k6 | k6
              · exact col_P1_40_14 w h0 h0' (by linarith) (by linarith) h2 h3
              · exact col_P1_40_15 w h0 h0' (by linarith) (by linarith) h2 h3

theorem strip_P1_4 (w : Fin 7 → ℝ) (h0 : 3 ≤ w 0) (h0' : w 0 < (7/2)) (h1 : 8 ≤ w 1) (h1' : w 1 < 16) (h2 : w 1 ≤ w 2) (h3 : w 2 < 32) :
    ∃ b ∈ p1Boxes, BoxMemT b w := by
  rcases lt_or_ge (w 1) 9 with k0 | k0
  · exact col_P1_48_8 w h0 h0' (by linarith) (by linarith) h2 h3
  · rcases lt_or_ge (w 1) 10 with k1 | k1
    · exact col_P1_48_9 w h0 h0' (by linarith) (by linarith) h2 h3
    · rcases lt_or_ge (w 1) 11 with k2 | k2
      · exact col_P1_48_10 w h0 h0' (by linarith) (by linarith) h2 h3
      · rcases lt_or_ge (w 1) 12 with k3 | k3
        · exact col_P1_48_11 w h0 h0' (by linarith) (by linarith) h2 h3
        · rcases lt_or_ge (w 1) 13 with k4 | k4
          · exact col_P1_48_12 w h0 h0' (by linarith) (by linarith) h2 h3
          · rcases lt_or_ge (w 1) 14 with k5 | k5
            · exact col_P1_48_13 w h0 h0' (by linarith) (by linarith) h2 h3
            · rcases lt_or_ge (w 1) 15 with k6 | k6
              · exact col_P1_48_14 w h0 h0' (by linarith) (by linarith) h2 h3
              · exact col_P1_48_15 w h0 h0' (by linarith) (by linarith) h2 h3

theorem strip_P1_5 (w : Fin 7 → ℝ) (h0 : (7/2) ≤ w 0) (h0' : w 0 < 4) (h1 : 8 ≤ w 1) (h1' : w 1 < 16) (h2 : w 1 ≤ w 2) (h3 : w 2 < 32) :
    ∃ b ∈ p1Boxes, BoxMemT b w := by
  rcases lt_or_ge (w 1) 9 with k0 | k0
  · exact col_P1_56_8 w h0 h0' (by linarith) (by linarith) h2 h3
  · rcases lt_or_ge (w 1) 10 with k1 | k1
    · exact col_P1_56_9 w h0 h0' (by linarith) (by linarith) h2 h3
    · rcases lt_or_ge (w 1) 11 with k2 | k2
      · exact col_P1_56_10 w h0 h0' (by linarith) (by linarith) h2 h3
      · rcases lt_or_ge (w 1) 12 with k3 | k3
        · exact col_P1_56_11 w h0 h0' (by linarith) (by linarith) h2 h3
        · rcases lt_or_ge (w 1) 13 with k4 | k4
          · exact col_P1_56_12 w h0 h0' (by linarith) (by linarith) h2 h3
          · rcases lt_or_ge (w 1) 14 with k5 | k5
            · exact col_P1_56_13 w h0 h0' (by linarith) (by linarith) h2 h3
            · rcases lt_or_ge (w 1) 15 with k6 | k6
              · exact col_P1_56_14 w h0 h0' (by linarith) (by linarith) h2 h3
              · exact col_P1_56_15 w h0 h0' (by linarith) (by linarith) h2 h3

theorem strip_P1_6 (w : Fin 7 → ℝ) (h0 : 4 ≤ w 0) (h0' : w 0 < (9/2)) (h1 : 8 ≤ w 1) (h1' : w 1 < 16) (h2 : w 1 ≤ w 2) (h3 : w 2 < 32) :
    ∃ b ∈ p1Boxes, BoxMemT b w := by
  rcases lt_or_ge (w 1) 9 with k0 | k0
  · exact col_P1_64_8 w h0 h0' (by linarith) (by linarith) h2 h3
  · rcases lt_or_ge (w 1) 10 with k1 | k1
    · exact col_P1_64_9 w h0 h0' (by linarith) (by linarith) h2 h3
    · rcases lt_or_ge (w 1) 11 with k2 | k2
      · exact col_P1_64_10 w h0 h0' (by linarith) (by linarith) h2 h3
      · rcases lt_or_ge (w 1) 12 with k3 | k3
        · exact col_P1_64_11 w h0 h0' (by linarith) (by linarith) h2 h3
        · rcases lt_or_ge (w 1) 13 with k4 | k4
          · exact col_P1_64_12 w h0 h0' (by linarith) (by linarith) h2 h3
          · rcases lt_or_ge (w 1) 14 with k5 | k5
            · exact col_P1_64_13 w h0 h0' (by linarith) (by linarith) h2 h3
            · rcases lt_or_ge (w 1) 15 with k6 | k6
              · exact col_P1_64_14 w h0 h0' (by linarith) (by linarith) h2 h3
              · exact col_P1_64_15 w h0 h0' (by linarith) (by linarith) h2 h3

theorem strip_P1_7 (w : Fin 7 → ℝ) (h0 : (9/2) ≤ w 0) (h0' : w 0 < 5) (h1 : 8 ≤ w 1) (h1' : w 1 < 16) (h2 : w 1 ≤ w 2) (h3 : w 2 < 32) :
    ∃ b ∈ p1Boxes, BoxMemT b w := by
  rcases lt_or_ge (w 1) 9 with k0 | k0
  · exact col_P1_72_8 w h0 h0' (by linarith) (by linarith) h2 h3
  · rcases lt_or_ge (w 1) 10 with k1 | k1
    · exact col_P1_72_9 w h0 h0' (by linarith) (by linarith) h2 h3
    · rcases lt_or_ge (w 1) 11 with k2 | k2
      · exact col_P1_72_10 w h0 h0' (by linarith) (by linarith) h2 h3
      · rcases lt_or_ge (w 1) 12 with k3 | k3
        · exact col_P1_72_11 w h0 h0' (by linarith) (by linarith) h2 h3
        · rcases lt_or_ge (w 1) 13 with k4 | k4
          · exact col_P1_72_12 w h0 h0' (by linarith) (by linarith) h2 h3
          · rcases lt_or_ge (w 1) 14 with k5 | k5
            · exact col_P1_72_13 w h0 h0' (by linarith) (by linarith) h2 h3
            · rcases lt_or_ge (w 1) 15 with k6 | k6
              · exact col_P1_72_14 w h0 h0' (by linarith) (by linarith) h2 h3
              · exact col_P1_72_15 w h0 h0' (by linarith) (by linarith) h2 h3

theorem p1_tiling_T (w : Fin 7 → ℝ) (h0 : 1 ≤ w 0) (h1 : w 0 < 5) (h2 : 8 ≤ w 1) (h3 : w 1 < 16)
    (h4 : w 1 ≤ w 2) (h5 : w 2 < 32) :
    ∃ b ∈ p1Boxes, BoxMemT b w := by
  rcases lt_or_ge (w 0) (3/2) with g0 | g0
  · exact strip_P1_0 w (by linarith) (by linarith) (by linarith) (by linarith) h4 h5
  · rcases lt_or_ge (w 0) 2 with g1 | g1
    · exact strip_P1_1 w (by linarith) (by linarith) (by linarith) (by linarith) h4 h5
    · rcases lt_or_ge (w 0) (5/2) with g2 | g2
      · exact strip_P1_2 w (by linarith) (by linarith) (by linarith) (by linarith) h4 h5
      · rcases lt_or_ge (w 0) 3 with g3 | g3
        · exact strip_P1_3 w (by linarith) (by linarith) (by linarith) (by linarith) h4 h5
        · rcases lt_or_ge (w 0) (7/2) with g4 | g4
          · exact strip_P1_4 w (by linarith) (by linarith) (by linarith) (by linarith) h4 h5
          · rcases lt_or_ge (w 0) 4 with g5 | g5
            · exact strip_P1_5 w (by linarith) (by linarith) (by linarith) (by linarith) h4 h5
            · rcases lt_or_ge (w 0) (9/2) with g6 | g6
              · exact strip_P1_6 w (by linarith) (by linarith) (by linarith) (by linarith) h4 h5
              · exact strip_P1_7 w (by linarith) (by linarith) (by linarith) (by linarith) h4 h5

theorem strip_P2_0 (w : Fin 7 → ℝ) (h0 : 1 ≤ w 0) (h0' : w 0 < (3/2)) (h1 : 14 ≤ w 1) (h1' : w 1 < 16) (h2 : w 1 ≤ w 2) :
    ∃ b ∈ p2Boxes, BoxMemT b w := by
  rcases lt_or_ge (w 1) 15 with k0 | k0
  · exact col_P2_16_14 w h0 h0' (by linarith) (by linarith) h2
  · exact col_P2_16_15 w h0 h0' (by linarith) (by linarith) h2

theorem strip_P2_1 (w : Fin 7 → ℝ) (h0 : (3/2) ≤ w 0) (h0' : w 0 < 2) (h1 : 14 ≤ w 1) (h1' : w 1 < 16) (h2 : w 1 ≤ w 2) :
    ∃ b ∈ p2Boxes, BoxMemT b w := by
  rcases lt_or_ge (w 1) 15 with k0 | k0
  · exact col_P2_24_14 w h0 h0' (by linarith) (by linarith) h2
  · exact col_P2_24_15 w h0 h0' (by linarith) (by linarith) h2

theorem strip_P2_2 (w : Fin 7 → ℝ) (h0 : 2 ≤ w 0) (h0' : w 0 < (5/2)) (h1 : 14 ≤ w 1) (h1' : w 1 < 16) (h2 : w 1 ≤ w 2) :
    ∃ b ∈ p2Boxes, BoxMemT b w := by
  rcases lt_or_ge (w 1) 15 with k0 | k0
  · exact col_P2_32_14 w h0 h0' (by linarith) (by linarith) h2
  · exact col_P2_32_15 w h0 h0' (by linarith) (by linarith) h2

theorem strip_P2_3 (w : Fin 7 → ℝ) (h0 : (5/2) ≤ w 0) (h0' : w 0 < 3) (h1 : 14 ≤ w 1) (h1' : w 1 < 16) (h2 : w 1 ≤ w 2) :
    ∃ b ∈ p2Boxes, BoxMemT b w := by
  rcases lt_or_ge (w 1) 15 with k0 | k0
  · exact col_P2_40_14 w h0 h0' (by linarith) (by linarith) h2
  · exact col_P2_40_15 w h0 h0' (by linarith) (by linarith) h2

theorem strip_P2_4 (w : Fin 7 → ℝ) (h0 : 3 ≤ w 0) (h0' : w 0 < (7/2)) (h1 : 14 ≤ w 1) (h1' : w 1 < 16) (h2 : w 1 ≤ w 2) :
    ∃ b ∈ p2Boxes, BoxMemT b w := by
  rcases lt_or_ge (w 1) 15 with k0 | k0
  · exact col_P2_48_14 w h0 h0' (by linarith) (by linarith) h2
  · exact col_P2_48_15 w h0 h0' (by linarith) (by linarith) h2

theorem strip_P2_5 (w : Fin 7 → ℝ) (h0 : (7/2) ≤ w 0) (h0' : w 0 < 4) (h1 : 14 ≤ w 1) (h1' : w 1 < 16) (h2 : w 1 ≤ w 2) :
    ∃ b ∈ p2Boxes, BoxMemT b w := by
  rcases lt_or_ge (w 1) 15 with k0 | k0
  · exact col_P2_56_14 w h0 h0' (by linarith) (by linarith) h2
  · exact col_P2_56_15 w h0 h0' (by linarith) (by linarith) h2

theorem strip_P2_6 (w : Fin 7 → ℝ) (h0 : 4 ≤ w 0) (h0' : w 0 < (9/2)) (h1 : 14 ≤ w 1) (h1' : w 1 < 16) (h2 : w 1 ≤ w 2) :
    ∃ b ∈ p2Boxes, BoxMemT b w := by
  rcases lt_or_ge (w 1) 15 with k0 | k0
  · exact col_P2_64_14 w h0 h0' (by linarith) (by linarith) h2
  · exact col_P2_64_15 w h0 h0' (by linarith) (by linarith) h2

theorem strip_P2_7 (w : Fin 7 → ℝ) (h0 : (9/2) ≤ w 0) (h0' : w 0 < 5) (h1 : 14 ≤ w 1) (h1' : w 1 < 16) (h2 : w 1 ≤ w 2) :
    ∃ b ∈ p2Boxes, BoxMemT b w := by
  rcases lt_or_ge (w 1) 15 with k0 | k0
  · exact col_P2_72_14 w h0 h0' (by linarith) (by linarith) h2
  · exact col_P2_72_15 w h0 h0' (by linarith) (by linarith) h2

theorem strip_P2_8 (w : Fin 7 → ℝ) (h0 : 5 ≤ w 0) (h0' : w 0 < (81/16)) (h1 : 14 ≤ w 1) (h1' : w 1 < 16) (h2 : w 1 ≤ w 2) :
    ∃ b ∈ p2Boxes, BoxMemT b w := by
  rcases lt_or_ge (w 1) 15 with k0 | k0
  · exact col_P2_80_14 w h0 h0' (by linarith) (by linarith) h2
  · exact col_P2_80_15 w h0 h0' (by linarith) (by linarith) h2

theorem strip_P2_9 (w : Fin 7 → ℝ) (h0 : (81/16) ≤ w 0) (h0' : w 0 < (41/8)) (h1 : 14 ≤ w 1) (h1' : w 1 < 16) (h2 : w 1 ≤ w 2) :
    ∃ b ∈ p2Boxes, BoxMemT b w := by
  rcases lt_or_ge (w 1) 15 with k0 | k0
  · exact col_P2_81_14 w h0 h0' (by linarith) (by linarith) h2
  · exact col_P2_81_15 w h0 h0' (by linarith) (by linarith) h2

theorem strip_P2_10 (w : Fin 7 → ℝ) (h0 : (41/8) ≤ w 0) (h0' : w 0 < (83/16)) (h1 : 14 ≤ w 1) (h1' : w 1 < 16) (h2 : w 1 ≤ w 2) :
    ∃ b ∈ p2Boxes, BoxMemT b w := by
  rcases lt_or_ge (w 1) 15 with k0 | k0
  · exact col_P2_82_14 w h0 h0' (by linarith) (by linarith) h2
  · exact col_P2_82_15 w h0 h0' (by linarith) (by linarith) h2

theorem strip_P2_11 (w : Fin 7 → ℝ) (h0 : (83/16) ≤ w 0) (h0' : w 0 < (21/4)) (h1 : 14 ≤ w 1) (h1' : w 1 < 16) (h2 : w 1 ≤ w 2) :
    ∃ b ∈ p2Boxes, BoxMemT b w := by
  rcases lt_or_ge (w 1) 15 with k0 | k0
  · exact col_P2_83_14 w h0 h0' (by linarith) (by linarith) h2
  · exact col_P2_83_15 w h0 h0' (by linarith) (by linarith) h2

theorem strip_P2_12 (w : Fin 7 → ℝ) (h0 : (21/4) ≤ w 0) (h0' : w 0 < (85/16)) (h1 : 14 ≤ w 1) (h1' : w 1 < 16) (h2 : w 1 ≤ w 2) :
    ∃ b ∈ p2Boxes, BoxMemT b w := by
  rcases lt_or_ge (w 1) 15 with k0 | k0
  · exact col_P2_84_14 w h0 h0' (by linarith) (by linarith) h2
  · exact col_P2_84_15 w h0 h0' (by linarith) (by linarith) h2

theorem strip_P2_13 (w : Fin 7 → ℝ) (h0 : (85/16) ≤ w 0) (h0' : w 0 < (43/8)) (h1 : 14 ≤ w 1) (h1' : w 1 < 16) (h2 : w 1 ≤ w 2) :
    ∃ b ∈ p2Boxes, BoxMemT b w := by
  rcases lt_or_ge (w 1) 15 with k0 | k0
  · exact col_P2_85_14 w h0 h0' (by linarith) (by linarith) h2
  · exact col_P2_85_15 w h0 h0' (by linarith) (by linarith) h2

theorem strip_P2_14 (w : Fin 7 → ℝ) (h0 : (43/8) ≤ w 0) (h0' : w 0 < (87/16)) (h1 : 14 ≤ w 1) (h1' : w 1 < 16) (h2 : w 1 ≤ w 2) :
    ∃ b ∈ p2Boxes, BoxMemT b w := by
  rcases lt_or_ge (w 1) 15 with k0 | k0
  · exact col_P2_86_14 w h0 h0' (by linarith) (by linarith) h2
  · exact col_P2_86_15 w h0 h0' (by linarith) (by linarith) h2

theorem strip_P2_15 (w : Fin 7 → ℝ) (h0 : (87/16) ≤ w 0) (h0' : w 0 < (11/2)) (h1 : 14 ≤ w 1) (h1' : w 1 < 16) (h2 : w 1 ≤ w 2) :
    ∃ b ∈ p2Boxes, BoxMemT b w := by
  rcases lt_or_ge (w 1) 15 with k0 | k0
  · exact col_P2_87_14 w h0 h0' (by linarith) (by linarith) h2
  · exact col_P2_87_15 w h0 h0' (by linarith) (by linarith) h2

theorem p2_tiling_T (w : Fin 7 → ℝ) (h0 : 1 ≤ w 0) (h1 : w 0 < 11 / 2) (h2 : 14 ≤ w 1) (h3 : w 1 < 16)
    (h4 : w 1 ≤ w 2) :
    ∃ b ∈ p2Boxes, BoxMemT b w := by
  rcases lt_or_ge (w 0) (3/2) with g0 | g0
  · exact strip_P2_0 w (by linarith) (by linarith) (by linarith) (by linarith) h4
  · rcases lt_or_ge (w 0) 2 with g1 | g1
    · exact strip_P2_1 w (by linarith) (by linarith) (by linarith) (by linarith) h4
    · rcases lt_or_ge (w 0) (5/2) with g2 | g2
      · exact strip_P2_2 w (by linarith) (by linarith) (by linarith) (by linarith) h4
      · rcases lt_or_ge (w 0) 3 with g3 | g3
        · exact strip_P2_3 w (by linarith) (by linarith) (by linarith) (by linarith) h4
        · rcases lt_or_ge (w 0) (7/2) with g4 | g4
          · exact strip_P2_4 w (by linarith) (by linarith) (by linarith) (by linarith) h4
          · rcases lt_or_ge (w 0) 4 with g5 | g5
            · exact strip_P2_5 w (by linarith) (by linarith) (by linarith) (by linarith) h4
            · rcases lt_or_ge (w 0) (9/2) with g6 | g6
              · exact strip_P2_6 w (by linarith) (by linarith) (by linarith) (by linarith) h4
              · rcases lt_or_ge (w 0) 5 with g7 | g7
                · exact strip_P2_7 w (by linarith) (by linarith) (by linarith) (by linarith) h4
                · rcases lt_or_ge (w 0) (81/16) with g8 | g8
                  · exact strip_P2_8 w (by linarith) (by linarith) (by linarith) (by linarith) h4
                  · rcases lt_or_ge (w 0) (41/8) with g9 | g9
                    · exact strip_P2_9 w (by linarith) (by linarith) (by linarith) (by linarith) h4
                    · rcases lt_or_ge (w 0) (83/16) with g10 | g10
                      · exact strip_P2_10 w (by linarith) (by linarith) (by linarith) (by linarith) h4
                      · rcases lt_or_ge (w 0) (21/4) with g11 | g11
                        · exact strip_P2_11 w (by linarith) (by linarith) (by linarith) (by linarith) h4
                        · rcases lt_or_ge (w 0) (85/16) with g12 | g12
                          · exact strip_P2_12 w (by linarith) (by linarith) (by linarith) (by linarith) h4
                          · rcases lt_or_ge (w 0) (43/8) with g13 | g13
                            · exact strip_P2_13 w (by linarith) (by linarith) (by linarith) (by linarith) h4
                            · rcases lt_or_ge (w 0) (87/16) with g14 | g14
                              · exact strip_P2_14 w (by linarith) (by linarith) (by linarith) (by linarith) h4
                              · exact strip_P2_15 w (by linarith) (by linarith) (by linarith) (by linarith) h4

end Delta5.Written
