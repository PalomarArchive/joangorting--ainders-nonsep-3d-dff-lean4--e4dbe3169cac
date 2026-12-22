/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under Apache-2.0 license.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Standalone Challenge Specification: Three-Tier Strict Hierarchy of 3D Geometric Dual Feasible Functions

Compiles in isolation against Mathlib `v4.36.0` only. Declares the 8 headline theorems certifying
both inclusions and strict separations of the three-tier hierarchy
$$\mathrm{conv}(\mathrm{Sep}_{1\text{D}}) \;\subsetneq\; \mathrm{Meas}_{3\text{D}} \;\subsetneq\; \mathrm{DFF}_{3\text{D}}$$
over `ℝ` for both fixed-orientation and 90°-rotatable 3D Orthogonal Bin Packing.
-/

@[expose] public section

noncomputable section

namespace NonSep3DDFF

structure Box where
  w : ℝ
  h : ℝ
  d : ℝ

structure Placed where
  box : Box
  x : ℝ
  y : ℝ
  z : ℝ

def Placed.InBin (p : Placed) : Prop :=
  0 < p.box.w ∧ 0 < p.box.h ∧ 0 < p.box.d ∧
  0 ≤ p.x ∧ 0 ≤ p.y ∧ 0 ≤ p.z ∧
  p.x + p.box.w ≤ 1 ∧ p.y + p.box.h ≤ 1 ∧ p.z + p.box.d ≤ 1

def Sep (p q : Placed) : Prop :=
  p.x + p.box.w ≤ q.x ∨ q.x + q.box.w ≤ p.x ∨
  p.y + p.box.h ≤ q.y ∨ q.y + q.box.h ≤ p.y ∨
  p.z + p.box.d ≤ q.z ∨ q.z + q.box.d ≤ p.z

def ValidPacking (P : List Placed) : Prop :=
  (∀ p ∈ P, p.InBin) ∧ P.Pairwise Sep

def Valid3DDFF (F : Box → ℝ) : Prop :=
  (∀ b, 0 ≤ F b) ∧
  ∀ P : List Placed, ValidPacking P → (P.map (fun p => F p.box)).sum ≤ 1

def IsRotationOf (b' b : Box) : Prop :=
  b' = ⟨b.w, b.h, b.d⟩ ∨ b' = ⟨b.w, b.d, b.h⟩ ∨
  b' = ⟨b.h, b.w, b.d⟩ ∨ b' = ⟨b.h, b.d, b.w⟩ ∨
  b' = ⟨b.d, b.w, b.h⟩ ∨ b' = ⟨b.d, b.h, b.w⟩

def IsS3Sym (F : Box → ℝ) : Prop :=
  ∀ b b', IsRotationOf b' b → F b' = F b

def FixedBinPacking (I : List Box) (bins : List (List Placed)) : Prop :=
  (∀ B ∈ bins, ValidPacking B) ∧ (bins.flatMap (List.map Placed.box)).Perm I

def RotatableBinPacking (I : List Box) (bins : List (List Placed)) : Prop :=
  (∀ B ∈ bins, ValidPacking B) ∧
  ∃ I' : List Box, (bins.flatMap (List.map Placed.box)).Perm I' ∧ List.Forall₂ IsRotationOf I' I

def IsDFF1D (u : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ u x) ∧
  ∀ S : List ℝ, (∀ x ∈ S, 0 ≤ x ∧ x ≤ 1) → S.sum ≤ 1 → (S.map u).sum ≤ 1

def prodDFF (u : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) (b : Box) : ℝ :=
  if 0 ≤ b.w ∧ b.w ≤ 1 ∧ 0 ≤ b.h ∧ b.h ≤ 1 ∧ 0 ≤ b.d ∧ b.d ≤ 1 then
    u.1 b.w * u.2.1 b.h * u.2.2 b.d
  else 0

def IsConvCombSep (C : List (ℝ × ((ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)))) : Prop :=
  (∀ c ∈ C, 0 ≤ c.1 ∧ IsDFF1D c.2.1 ∧ IsDFF1D c.2.2.1 ∧ IsDFF1D c.2.2.2) ∧
  (C.map Prod.fst).sum = 1

def evalConvCombSep (C : List (ℝ × ((ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)))) (b : Box) : ℝ :=
  (C.map (fun c => c.1 * prodDFF c.2 b)).sum

def InOpenBox (p : Placed) (pt : ℝ × ℝ × ℝ) : Prop :=
  p.x < pt.1 ∧ pt.1 < p.x + p.box.w ∧
  p.y < pt.2.1 ∧ pt.2.1 < p.y + p.box.h ∧
  p.z < pt.2.2 ∧ pt.2.2 < p.z + p.box.d

def OpenBoxSet (p : Placed) : Set (ℝ × ℝ × ℝ) := {pt | InOpenBox p pt}

structure CubeMeasure where
  measureBox : Placed → ℝ
  hnonneg : ∀ p, 0 ≤ measureBox p
  hfrac : ∀ FP : List (ℝ × Placed),
    (∀ wp ∈ FP, 0 ≤ wp.1 ∧ wp.2.InBin) →
    (∀ pt : ℝ × ℝ × ℝ,
      (FP.map (fun wp => @ite ℝ (InOpenBox wp.2 pt) (Classical.propDecidable _) wp.1 0)).sum ≤ 1) →
    (FP.map (fun wp => wp.1 * measureBox wp.2)).sum ≤ 1

def IsMeasureInducedBy (F : Box → ℝ) (M : CubeMeasure) : Prop :=
  (∀ b, 0 ≤ F b) ∧ ∀ p : Placed, p.InBin → F p.box ≤ M.measureBox p

def IsBorelMeasureInducedBy (F : Box → ℝ) (μ : MeasureTheory.Measure (ℝ × ℝ × ℝ)) : Prop :=
  (∀ b, 0 ≤ F b) ∧ ∀ p : Placed, p.InBin → F p.box ≤ (μ (OpenBoxSet p)).toReal

structure IntPlaced where
  w : ℕ
  h : ℕ
  d : ℕ
  x : ℕ
  y : ℕ
  z : ℕ

def IntPlaced.InGrid (N : ℕ) (p : IntPlaced) : Prop :=
  p.x + p.w ≤ N ∧ p.y + p.h ≤ N ∧ p.z + p.d ≤ N

def IntSep (p q : IntPlaced) : Prop :=
  p.x + p.w ≤ q.x ∨ q.x + q.w ≤ p.x ∨
  p.y + p.h ≤ q.y ∨ q.y + q.h ≤ p.y ∨
  p.z + p.d ≤ q.z ∨ q.z + q.d ≤ p.z

def ValidIntPacking (N : ℕ) (P : List IntPlaced) : Prop :=
  (∀ p ∈ P, p.InGrid N) ∧ P.Pairwise IntSep

def roundPlaced (φ : ℝ → ℕ) (p : Placed) : IntPlaced :=
  ⟨φ p.box.w, φ p.box.h, φ p.box.d, φ p.x, φ p.y, φ p.z⟩

def phiStrict (M : ℕ) (w : ℝ) : ℕ :=
  Int.toNat (⌈(M : ℝ) * w⌉ - 1)

def F_face (b : Box) : ℝ :=
  if (1/4 < b.w ∧ 1/2 < b.h ∧ 1/2 < b.d) ∨
     (1/2 < b.w ∧ 1/4 < b.h ∧ 1/2 < b.d) ∨
     (1/2 < b.w ∧ 1/2 < b.h ∧ 1/4 < b.d) then 1/6 else 0

def I_face : List Box :=
  [⟨33/100, 67/100, 67/100⟩, ⟨67/100, 33/100, 67/100⟩, ⟨67/100, 67/100, 33/100⟩]

def I_face_27 : List Box := (List.replicate 9 I_face).flatten

def F_face24 (b : Box) : ℝ :=
  if (1/5 < b.w ∧ 3/5 < b.h ∧ 3/5 < b.d) ∨
     (3/5 < b.w ∧ 1/5 < b.h ∧ 3/5 < b.d) ∨
     (3/5 < b.w ∧ 3/5 < b.h ∧ 1/5 < b.d) then 1/6 else 0

def I_24 : List Box :=
  [⟨21/100, 67/100, 67/100⟩, ⟨67/100, 21/100, 67/100⟩, ⟨67/100, 67/100, 21/100⟩]

def Phi (s₁ s₂ s₃ : ℝ) (u₁ u₂ u₃ : ℝ → ℝ) (b : Box) : ℝ :=
  if 1 - s₁ < b.w ∧ 1 - s₂ < b.h ∧ 1 - s₃ < b.d then 1
  else if 1/2 < b.w ∧ 1/2 < b.h ∧ 1/2 < b.d then min (u₁ b.w) (min (u₂ b.h) (u₃ b.d))
  else if s₁ < b.w ∧ 1 - s₂ < b.h ∧ 1 - s₃ < b.d then u₁ b.w
  else if 1 - s₁ < b.w ∧ s₂ < b.h ∧ 1 - s₃ < b.d then u₂ b.h
  else if 1 - s₁ < b.w ∧ 1 - s₂ < b.h ∧ s₃ < b.d then u₃ b.d
  else 0

def PhiGuarded (s₁ s₂ s₃ : ℝ) (u₁ u₂ u₃ : ℝ → ℝ) (b : Box) : ℝ :=
  if b.w ≤ 1 ∧ b.h ≤ 1 ∧ b.d ≤ 1 then Phi s₁ s₂ s₃ u₁ u₂ u₃ b else 0

def uThird (x : ℝ) : ℝ := if 1/3 < x then 1/2 else 0

def Fstar : Box → ℝ :=
  PhiGuarded (1/3) (1/3) (1/3) uThird uThird uThird

def boxL : Box := ⟨2/5, 9/10, 9/10⟩
def boxB : Box := ⟨9/10, 2/5, 9/10⟩
def boxN : Box := ⟨9/10, 9/10, 2/5⟩
def boxT : Box := ⟨3/5, 3/5, 3/5⟩

def Istar : List Box := [boxL, boxB, boxN, boxT, boxT]

def Istar712 : List Box :=
  List.replicate 7 boxL ++ List.replicate 7 boxB ++ List.replicate 7 boxN ++ List.replicate 12 boxT

/-! ### The 8 Target Theorems -/

theorem dk7_hierarchy_inclusions :
    (∀ C, IsConvCombSep C → ∃ M : CubeMeasure, IsMeasureInducedBy (evalConvCombSep C) M) ∧
    (∀ F M, IsMeasureInducedBy F M → Valid3DDFF F) ∧
    (∀ (F : Box → ℝ) (μ : MeasureTheory.Measure (ℝ × ℝ × ℝ)), μ Set.univ ≤ 1 →
      IsBorelMeasureInducedBy F μ → ∃ M : CubeMeasure, IsMeasureInducedBy F M) := by
  sorry

theorem dk7_transfer_strict_threshold {M : ℕ} (hM : 1 ≤ M) {P : List Placed} (hP : ValidPacking P) :
    ValidIntPacking (M - 1) (P.map (roundPlaced (phiStrict M))) := by
  sorry

theorem dk7_tier1_strict_sep_face :
    Valid3DDFF F_face ∧ IsS3Sym F_face ∧
    (∃ M : CubeMeasure, IsMeasureInducedBy F_face M) ∧
    (I_face.map F_face).sum = 1/2 ∧
    (∀ C, IsConvCombSep C → (I_face.map (evalConvCombSep C)).sum ≤ 4/9) ∧
    (I_face_27.map F_face).sum = 9/2 ∧
    (∀ C, IsConvCombSep C → (I_face_27.map (evalConvCombSep C)).sum ≤ 4) ∧
    (∀ bins, RotatableBinPacking I_face_27 bins → 5 ≤ bins.length) := by
  sorry

theorem dk7_tier1_strict_sep_face24 :
    Valid3DDFF F_face24 ∧ IsS3Sym F_face24 ∧
    (∃ M : CubeMeasure, IsMeasureInducedBy F_face24 M) ∧
    (I_24.map F_face24).sum = 1/2 ∧
    (∀ C, IsConvCombSep C → (I_24.map (evalConvCombSep C)).sum ≤ 27/64) := by
  sorry

theorem dk7_general_lifting_operator_valid {s₁ s₂ s₃ : ℝ}
    (hs₁0 : 0 < s₁) (hs₁ : s₁ ≤ 1/2)
    (hs₂0 : 0 < s₂) (hs₂ : s₂ ≤ 1/2)
    (hs₃0 : 0 < s₃) (hs₃ : s₃ ≤ 1/2)
    {u₁ u₂ u₃ : ℝ → ℝ} (hu₁ : IsDFF1D u₁) (hu₂ : IsDFF1D u₂) (hu₃ : IsDFF1D u₃) :
    Valid3DDFF (PhiGuarded s₁ s₂ s₃ u₁ u₂ u₃) := by
  sorry

theorem dk7_symmetric_lifting_operator_s3 (s : ℝ) (u : ℝ → ℝ) :
    IsS3Sym (PhiGuarded s s s u u u) := by
  sorry

theorem dk7_tier2_strict_sep_Istar :
    Valid3DDFF Fstar ∧ IsS3Sym Fstar ∧
    (Istar.map Fstar).sum = 5/2 ∧
    (∃ bins, FixedBinPacking Istar bins ∧ bins.length = 3) ∧
    (∀ bins, FixedBinPacking Istar bins → 3 ≤ bins.length) ∧
    (∀ bins, RotatableBinPacking Istar bins → 3 ≤ bins.length) ∧
    (∀ C, IsConvCombSep C → (Istar.map (evalConvCombSep C)).sum ≤ 2) ∧
    (∀ (F : Box → ℝ) (M : CubeMeasure), IsMeasureInducedBy F M → (Istar.map F).sum ≤ 2) ∧
    (∀ (F : Box → ℝ) (μ : MeasureTheory.Measure (ℝ × ℝ × ℝ)), μ Set.univ ≤ 1 →
      IsBorelMeasureInducedBy F μ → (Istar.map F).sum ≤ 2) := by
  sorry

theorem dk7_tier2_strict_gap_11_8_Istar712 :
    (Istar712.map Fstar).sum = 33/2 ∧
    (∃ bins, FixedBinPacking Istar712 bins ∧ bins.length = 17) ∧
    (∀ bins, RotatableBinPacking Istar712 bins → 17 ≤ bins.length) ∧
    (∀ C, IsConvCombSep C → (Istar712.map (evalConvCombSep C)).sum ≤ 12) ∧
    (∀ (F : Box → ℝ) (M : CubeMeasure), IsMeasureInducedBy F M → (Istar712.map F).sum ≤ 12) ∧
    (∀ (F : Box → ℝ) (μ : MeasureTheory.Measure (ℝ × ℝ × ℝ)), μ Set.univ ≤ 1 →
      IsBorelMeasureInducedBy F μ → (Istar712.map F).sum ≤ 12) := by
  sorry

end NonSep3DDFF
