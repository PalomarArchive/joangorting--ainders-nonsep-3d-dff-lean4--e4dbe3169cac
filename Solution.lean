/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under Apache-2.0 license.
-/
module

public import NonSep3DDFF

/-!
# Solution Module: Machine-Checked Proofs of All 8 Target Theorems (Zero `sorry`)

Proves the exact 8 target theorems of `Challenge.lean` in namespace `NonSep3DDFF`
without importing `Challenge.lean`.
-/

@[expose] public section

namespace NonSep3DDFF

theorem dk7_hierarchy_inclusions :
    (∀ C, IsConvCombSep C → ∃ M : CubeMeasure, IsMeasureInducedBy (evalConvCombSep C) M) ∧
    (∀ F M, IsMeasureInducedBy F M → Valid3DDFF F) ∧
    (∀ (F : Box → ℝ) (μ : MeasureTheory.Measure (ℝ × ℝ × ℝ)), μ Set.univ ≤ 1 →
      IsBorelMeasureInducedBy F μ → ∃ M : CubeMeasure, IsMeasureInducedBy F M) :=
  ⟨fun _ hC => convCombSep_measureInduced hC,
   fun _ _ hFM => valid3DDFF_of_measureInduced hFM,
   fun _ μ hμ hFM => ⟨CubeMeasure.ofBorelMeasure μ hμ, hFM⟩⟩

theorem dk7_transfer_strict_threshold {M : ℕ} (hM : 1 ≤ M) {P : List Placed} (hP : ValidPacking P) :
    ValidIntPacking (M - 1) (P.map (roundPlaced (phiStrict M))) :=
  transfer_valid_packing (phiStrict_isSuperaddRounding hM) hP

theorem dk7_tier1_strict_sep_face :
    Valid3DDFF F_face ∧ IsS3Sym F_face ∧
    (∃ M : CubeMeasure, IsMeasureInducedBy F_face M) ∧
    (I_face.map F_face).sum = 1/2 ∧
    (∀ C, IsConvCombSep C → (I_face.map (evalConvCombSep C)).sum ≤ 4/9) ∧
    (I_face_27.map F_face).sum = 9/2 ∧
    (∀ C, IsConvCombSep C → (I_face_27.map (evalConvCombSep C)).sum ≤ 4) ∧
    (∀ bins, RotatableBinPacking I_face_27 bins → 5 ≤ bins.length) :=
  ⟨F_face_valid, F_face_S3Sym, ⟨CubeMeasure.ofPointMeasure O6, F_face_measureInduced⟩,
   I_face_F_face_eq, fun _ hC => I_face_sep_le_4_9 hC,
   I_face_27_F_face_eq, fun _ hC => I_face_27_sep_le_4 hC, fun _ hP => I_face_27_rotatable_bins_ge_5 hP⟩

theorem dk7_tier1_strict_sep_face24 :
    Valid3DDFF F_face24 ∧ IsS3Sym F_face24 ∧
    (∃ M : CubeMeasure, IsMeasureInducedBy F_face24 M) ∧
    (I_24.map F_face24).sum = 1/2 ∧
    (∀ C, IsConvCombSep C → (I_24.map (evalConvCombSep C)).sum ≤ 27/64) :=
  ⟨F_face24_valid, F_face24_S3Sym, ⟨CubeMeasure.ofPointMeasure O24, F_face24_measureInduced⟩,
   I_24_F_face24_eq, fun _ hC => I_24_sep_le_27_64 hC⟩

theorem dk7_general_lifting_operator_valid {s₁ s₂ s₃ : ℝ}
    (hs₁0 : 0 < s₁) (hs₁ : s₁ ≤ 1/2)
    (hs₂0 : 0 < s₂) (hs₂ : s₂ ≤ 1/2)
    (hs₃0 : 0 < s₃) (hs₃ : s₃ ≤ 1/2)
    {u₁ u₂ u₃ : ℝ → ℝ} (hu₁ : IsDFF1D u₁) (hu₂ : IsDFF1D u₂) (hu₃ : IsDFF1D u₃) :
    Valid3DDFF (PhiGuarded s₁ s₂ s₃ u₁ u₂ u₃) :=
  Phi_valid hs₁0 hs₁ hs₂0 hs₂ hs₃0 hs₃ hu₁ hu₂ hu₃

theorem dk7_symmetric_lifting_operator_s3 (s : ℝ) (u : ℝ → ℝ) :
    IsS3Sym (PhiGuarded s s s u u u) :=
  Phi_sym_S3Sym s u

theorem dk7_tier2_strict_sep_Istar :
    Valid3DDFF Fstar ∧ IsS3Sym Fstar ∧
    (Istar.map Fstar).sum = 5/2 ∧
    (∃ bins, FixedBinPacking Istar bins ∧ bins.length = 3) ∧
    (∀ bins, FixedBinPacking Istar bins → 3 ≤ bins.length) ∧
    (∀ bins, RotatableBinPacking Istar bins → 3 ≤ bins.length) ∧
    (∀ C, IsConvCombSep C → (Istar.map (evalConvCombSep C)).sum ≤ 2) ∧
    (∀ (F : Box → ℝ) (M : CubeMeasure), IsMeasureInducedBy F M → (Istar.map F).sum ≤ 2) ∧
    (∀ (F : Box → ℝ) (μ : MeasureTheory.Measure (ℝ × ℝ × ℝ)), μ Set.univ ≤ 1 →
      IsBorelMeasureInducedBy F μ → (Istar.map F).sum ≤ 2) :=
  ⟨Fstar_valid, Fstar_S3Sym, Istar_Fstar_eq, ⟨Istar_opt_bins, Istar_opt_valid⟩,
   fun _ hP => Istar_fixed_bins_ge_3 hP, fun _ hP => Istar_rotatable_bins_ge_3 hP,
   fun _ hC => Istar_sep_le_2 hC, fun _ _ hFM => Istar_measure_le_2 hFM,
   fun _ _ hμ hFM => Istar_borel_measure_le_2 hμ hFM⟩

theorem dk7_tier2_strict_gap_11_8_Istar712 :
    (Istar712.map Fstar).sum = 33/2 ∧
    (∃ bins, FixedBinPacking Istar712 bins ∧ bins.length = 17) ∧
    (∀ bins, RotatableBinPacking Istar712 bins → 17 ≤ bins.length) ∧
    (∀ C, IsConvCombSep C → (Istar712.map (evalConvCombSep C)).sum ≤ 12) ∧
    (∀ (F : Box → ℝ) (M : CubeMeasure), IsMeasureInducedBy F M → (Istar712.map F).sum ≤ 12) ∧
    (∀ (F : Box → ℝ) (μ : MeasureTheory.Measure (ℝ × ℝ × ℝ)), μ Set.univ ≤ 1 →
      IsBorelMeasureInducedBy F μ → (Istar712.map F).sum ≤ 12) :=
  ⟨Istar712_Fstar_eq, ⟨Istar712_opt_bins, Istar712_opt_valid⟩,
   fun _ hP => Istar712_rotatable_bins_ge_17 hP,
   fun _ hC => Istar712_sep_le_12 hC,
   fun _ _ hFM => Istar712_measure_le_12 hFM,
   fun _ _ hμ hFM => Istar712_borel_measure_le_12 hμ hFM⟩

end NonSep3DDFF
