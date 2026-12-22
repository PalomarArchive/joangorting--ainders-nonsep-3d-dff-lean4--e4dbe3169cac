/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under Apache-2.0 license.
-/
module

public import NonSep3DDFF.Defs

/-!
# Tier 1 ⊊ Tier 2: Non-Product Voxel-Measure 3D-DFFs Instance-Wise Exceeding All Separable Products

Constructs two `S₃`-symmetric non-product voxel-measure 3D-DFFs directly over `ℝ`:
1. `F_face` (6-point octahedron measure `O6`): ratio `9/8 = 1.125` over every convex combination
   of separable 1D-product DFFs on the canonical MPV-type slab mixture `I_face` (and strict
   integer bin gap `5` vs `4` on the 27-item instance `I_face_27`).
2. `F_face24` (24-point face-core measure `O24` on the `4 × 4 × 4` strict grid): ratio
   `32/27 ≈ 1.1852` over every convex combination of separable 1D-product DFFs on `I_24`.
-/

@[expose] public section

noncomputable section

namespace NonSep3DDFF

/-! ### 1. The 6-Point Octahedron Voxel Measure `O6` and `F_face` -/

/-- The 6 face-center vertices of the regular octahedron inside `(0, 1)^3`, each with weight `1/6`. -/
def O6 : PointMeasure where
  pts := [
    (1/6, (1/4, 1/2, 1/2)),
    (1/6, (3/4, 1/2, 1/2)),
    (1/6, (1/2, 1/4, 1/2)),
    (1/6, (1/2, 3/4, 1/2)),
    (1/6, (1/2, 1/2, 1/4)),
    (1/6, (1/2, 1/2, 3/4))
  ]
  hnonneg := by
    intro pw hpw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpw
    rcases hpw with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  hsum := by norm_num

lemma F_face_S3Sym : IsS3Sym F_face := by
  have swap_hd : ∀ x y z : ℝ, F_face ⟨x, y, z⟩ = F_face ⟨x, z, y⟩ := by
    intro x y z; unfold F_face; congr 1; apply propext
    constructor <;> intro h <;> rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1, h3, h2⟩
    · exact Or.inr (Or.inr ⟨h1, h3, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h3, h2⟩)
    · exact Or.inl ⟨h1, h3, h2⟩
    · exact Or.inr (Or.inr ⟨h1, h3, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h3, h2⟩)
  have swap_wh : ∀ x y z : ℝ, F_face ⟨x, y, z⟩ = F_face ⟨y, x, z⟩ := by
    intro x y z; unfold F_face; congr 1; apply propext
    constructor <;> intro h <;> rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl ⟨h2, h1, h3⟩)
    · exact Or.inl ⟨h2, h1, h3⟩
    · exact Or.inr (Or.inr ⟨h2, h1, h3⟩)
    · exact Or.inr (Or.inl ⟨h2, h1, h3⟩)
    · exact Or.inl ⟨h2, h1, h3⟩
    · exact Or.inr (Or.inr ⟨h2, h1, h3⟩)
  intro b b' hrot
  rcases hrot with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact (swap_hd b.w b.h b.d).symm
  · exact (swap_wh b.w b.h b.d).symm
  · exact (swap_hd b.h b.d b.w).trans (swap_wh b.h b.w b.d)
  · exact (swap_wh b.d b.w b.h).trans (swap_hd b.w b.d b.h)
  · exact ((swap_wh b.d b.h b.w).trans (swap_hd b.h b.d b.w)).trans (swap_wh b.h b.w b.d)

private lemma interval_hits_half {x w : ℝ} (hx : 0 ≤ x) (hxw : x + w ≤ 1) (hw : 1/2 < w) :
    x < 1/2 ∧ 1/2 < x + w := ⟨by linarith, by linarith⟩

private lemma interval_hits_quarter_or_three_quarters' {x w : ℝ} (hx : 0 ≤ x) (hxw : x + w ≤ 1)
    (hw : 1/2 < w) :
    (x < 1/4 ∧ 1/4 < x + w) ∨ (x < 3/4 ∧ 3/4 < x + w) := by
  by_cases h : x < 1/4
  · exact Or.inl ⟨h, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩

private lemma interval_hits_grid4 {x w : ℝ} (hx : 0 ≤ x) (hxw : x + w ≤ 1) (hw : 1/4 < w) :
    (x < 1/4 ∧ 1/4 < x + w) ∨ (x < 1/2 ∧ 1/2 < x + w) ∨ (x < 3/4 ∧ 3/4 < x + w) := by
  by_cases h1 : x < 1/4
  · exact Or.inl ⟨h1, by linarith⟩
  · by_cases h2 : x < 1/2
    · exact Or.inr (Or.inl ⟨h2, by linarith⟩)
    · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

private lemma evalBox_O6_ge_of_mem {p : Placed} (pt : ℝ × ℝ × ℝ)
    (hmem : (1/6, pt) ∈ O6.pts) (hin : InOpenBox p pt) :
    (1/6 : ℝ) ≤ O6.evalBox p := by
  unfold PointMeasure.evalBox
  have hgen : ∀ L : List (ℝ × (ℝ × ℝ × ℝ)),
      (∀ pw ∈ L, 0 ≤ pw.1) → (1/6, pt) ∈ L →
      (1/6 : ℝ) ≤ (L.map (fun pw => @ite ℝ (InOpenBox p pw.2) (Classical.propDecidable _) pw.1 0)).sum := by
    intro L hnn hm
    induction L with
    | nil => simp at hm
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      have htail_nn : 0 ≤ (t.map (fun pw => @ite ℝ (InOpenBox p pw.2) (Classical.propDecidable _) pw.1 0)).sum := by
        apply sum_map_nonneg
        intro pw hpw
        split_ifs
        · exact hnn pw (by simp [hpw])
        · linarith
      have ha_nn : 0 ≤ @ite ℝ (InOpenBox p a.2) (Classical.propDecidable _) a.1 0 := by
        split_ifs
        · exact hnn a (by simp)
        · linarith
      rcases List.mem_cons.mp hm with rfl | hmt
      · rw [@ite_true_of _ _ (Classical.propDecidable _) _ _ hin]; linarith
      · have := ih (fun pw hpw => hnn pw (by simp [hpw])) hmt
        linarith
  exact hgen O6.pts O6.hnonneg hmem

/-- `F_face` is induced by the 6-point octahedron measure `O6`, hence is a valid Tier-2 3D-DFF! -/
theorem F_face_measureInduced : IsMeasureInducedBy F_face (CubeMeasure.ofPointMeasure O6) := by
  refine ⟨?_, ?_⟩
  · intro b; unfold F_face; split_ifs <;> norm_num
  · intro p hp
    unfold F_face
    split_ifs with hcond
    · change (1/6 : ℝ) ≤ O6.evalBox p
      rcases hcond with ⟨hw, hh, hd⟩ | ⟨hw, hh, hd⟩ | ⟨hw, hh, hd⟩
      · have hy := interval_hits_half hp.2.2.2.2.1 hp.2.2.2.2.2.2.2.1 hh
        have hz := interval_hits_half hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2 hd
        have hyq := interval_hits_quarter_or_three_quarters' hp.2.2.2.2.1 hp.2.2.2.2.2.2.2.1 hh
        rcases interval_hits_grid4 hp.2.2.2.1 hp.2.2.2.2.2.2.1 hw with hx1 | hx2 | hx3
        · exact evalBox_O6_ge_of_mem (1/4, 1/2, 1/2) (by simp [O6]) ⟨hx1.1, hx1.2, hy.1, hy.2, hz.1, hz.2⟩
        · rcases hyq with hy1 | hy3
          · exact evalBox_O6_ge_of_mem (1/2, 1/4, 1/2) (by simp [O6]) ⟨hx2.1, hx2.2, hy1.1, hy1.2, hz.1, hz.2⟩
          · exact evalBox_O6_ge_of_mem (1/2, 3/4, 1/2) (by simp [O6]) ⟨hx2.1, hx2.2, hy3.1, hy3.2, hz.1, hz.2⟩
        · exact evalBox_O6_ge_of_mem (3/4, 1/2, 1/2) (by simp [O6]) ⟨hx3.1, hx3.2, hy.1, hy.2, hz.1, hz.2⟩
      · have hx := interval_hits_half hp.2.2.2.1 hp.2.2.2.2.2.2.1 hw
        have hz := interval_hits_half hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2 hd
        have hxq := interval_hits_quarter_or_three_quarters' hp.2.2.2.1 hp.2.2.2.2.2.2.1 hw
        rcases interval_hits_grid4 hp.2.2.2.2.1 hp.2.2.2.2.2.2.2.1 hh with hy1 | hy2 | hy3
        · exact evalBox_O6_ge_of_mem (1/2, 1/4, 1/2) (by simp [O6]) ⟨hx.1, hx.2, hy1.1, hy1.2, hz.1, hz.2⟩
        · rcases hxq with hx1 | hx3
          · exact evalBox_O6_ge_of_mem (1/4, 1/2, 1/2) (by simp [O6]) ⟨hx1.1, hx1.2, hy2.1, hy2.2, hz.1, hz.2⟩
          · exact evalBox_O6_ge_of_mem (3/4, 1/2, 1/2) (by simp [O6]) ⟨hx3.1, hx3.2, hy2.1, hy2.2, hz.1, hz.2⟩
        · exact evalBox_O6_ge_of_mem (1/2, 3/4, 1/2) (by simp [O6]) ⟨hx.1, hx.2, hy3.1, hy3.2, hz.1, hz.2⟩
      · have hx := interval_hits_half hp.2.2.2.1 hp.2.2.2.2.2.2.1 hw
        have hy := interval_hits_half hp.2.2.2.2.1 hp.2.2.2.2.2.2.2.1 hh
        have hxq := interval_hits_quarter_or_three_quarters' hp.2.2.2.1 hp.2.2.2.2.2.2.1 hw
        rcases interval_hits_grid4 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2 hd with hz1 | hz2 | hz3
        · exact evalBox_O6_ge_of_mem (1/2, 1/2, 1/4) (by simp [O6]) ⟨hx.1, hx.2, hy.1, hy.2, hz1.1, hz1.2⟩
        · rcases hxq with hx1 | hx3
          · exact evalBox_O6_ge_of_mem (1/4, 1/2, 1/2) (by simp [O6]) ⟨hx1.1, hx1.2, hy.1, hy.2, hz2.1, hz2.2⟩
          · exact evalBox_O6_ge_of_mem (3/4, 1/2, 1/2) (by simp [O6]) ⟨hx3.1, hx3.2, hy.1, hy.2, hz2.1, hz2.2⟩
        · exact evalBox_O6_ge_of_mem (1/2, 1/2, 3/4) (by simp [O6]) ⟨hx.1, hx.2, hy.1, hy.2, hz3.1, hz3.2⟩
    · exact (CubeMeasure.ofPointMeasure O6).hnonneg p

theorem F_face_valid : Valid3DDFF F_face :=
  valid3DDFF_of_measureInduced F_face_measureInduced

lemma I_face_F_face_eq : (I_face.map F_face).sum = 1/2 := by
  unfold I_face F_face
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [ite_true_of (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩)]
  rw [ite_true_of (Or.inr (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩))]
  rw [ite_true_of (Or.inr (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩))]
  norm_num

/-- **Theorem (Tier 1 ⊊ Tier 2, Ratio `9/8 = 1.125`):**
Every finite convex combination of continuous separable 1D-product DFFs scores `≤ 4/9` on `I_face`,
whereas the non-product voxel-measure 3D-DFF `F_face` achieves `1/2 = (9/8) · (4/9)`. -/
theorem I_face_sep_le_4_9 {C : List (ℝ × ((ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)))} (hC : IsConvCombSep C) :
    (I_face.map (evalConvCombSep C)).sum ≤ 4/9 := by
  apply convCombSep_sum_le hC
  intro u₁ u₂ u₃ hu₁ hu₂ hu₃
  unfold I_face prodDFF
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [ite_true_of (by norm_num), ite_true_of (by norm_num), ite_true_of (by norm_num)]
  have h1a : 0 ≤ u₁ (33/100) := hu₁.1 _ (by norm_num) (by norm_num)
  have h2a : 0 ≤ u₂ (33/100) := hu₂.1 _ (by norm_num) (by norm_num)
  have h3a : 0 ≤ u₃ (33/100) := hu₃.1 _ (by norm_num) (by norm_num)
  have h1b : 0 ≤ u₁ (67/100) := hu₁.1 _ (by norm_num) (by norm_num)
  have h2b : 0 ≤ u₂ (67/100) := hu₂.1 _ (by norm_num) (by norm_num)
  have h3b : 0 ≤ u₃ (67/100) := hu₃.1 _ (by norm_num) (by norm_num)
  have h1_3 : 3 * u₁ (33/100) ≤ 1 := by
    have := hu₁.2 [33/100, 33/100, 33/100]
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by norm_num)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this; linarith
  have h2_3 : 3 * u₂ (33/100) ≤ 1 := by
    have := hu₂.2 [33/100, 33/100, 33/100]
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by norm_num)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this; linarith
  have h3_3 : 3 * u₃ (33/100) ≤ 1 := by
    have := hu₃.2 [33/100, 33/100, 33/100]
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num) (by norm_num)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this; linarith
  have h1_ab : u₁ (33/100) + u₁ (67/100) ≤ 1 := by
    have := hu₁.2 [33/100, 67/100]
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> norm_num) (by norm_num)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this; linarith
  have h2_ab : u₂ (33/100) + u₂ (67/100) ≤ 1 := by
    have := hu₂.2 [33/100, 67/100]
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> norm_num) (by norm_num)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this; linarith
  have h3_ab : u₃ (33/100) + u₃ (67/100) ≤ 1 := by
    have := hu₃.2 [33/100, 67/100]
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> norm_num) (by norm_num)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this; linarith
  set a₁ := u₁ (33/100); set a₂ := u₂ (33/100); set a₃ := u₃ (33/100)
  set b₁ := u₁ (67/100); set b₂ := u₂ (67/100); set b₃ := u₃ (67/100)
  have hstep1 : a₁ * b₂ * b₃ + b₁ * a₂ * b₃ + b₁ * b₂ * a₃ ≤
      a₁ * (1 - a₂) * (1 - a₃) + (1 - a₁) * a₂ * (1 - a₃) + (1 - a₁) * (1 - a₂) * a₃ := by
    have hbb1 : b₂ * b₃ ≤ (1 - a₂) * (1 - a₃) := by nlinarith
    have hbb2 : b₁ * b₃ ≤ (1 - a₁) * (1 - a₃) := by nlinarith
    have hbb3 : b₁ * b₂ ≤ (1 - a₁) * (1 - a₂) := by nlinarith
    have p1 : a₁ * (b₂ * b₃) ≤ a₁ * ((1 - a₂) * (1 - a₃)) := mul_le_mul_of_nonneg_left hbb1 h1a
    have p2 : a₂ * (b₁ * b₃) ≤ a₂ * ((1 - a₁) * (1 - a₃)) := mul_le_mul_of_nonneg_left hbb2 h2a
    have p3 : a₃ * (b₁ * b₂) ≤ a₃ * ((1 - a₁) * (1 - a₂)) := mul_le_mul_of_nonneg_left hbb3 h3a
    linarith
  set t₁ := 1 - 3 * a₁; set t₂ := 1 - 3 * a₂; set t₃ := 1 - 3 * a₃
  have ht1 : 0 ≤ t₁ := by linarith
  have ht2 : 0 ≤ t₂ := by linarith
  have ht3 : 0 ≤ t₃ := by linarith
  have hid : (4/9 : ℝ) - (a₁ * (1 - a₂) * (1 - a₃) + (1 - a₁) * a₂ * (1 - a₃) + (1 - a₁) * (1 - a₂) * a₃) =
      (t₁ * t₂ + t₂ * t₃ + t₃ * t₁ + t₁ * t₂ * t₃) / 9 := by
    simp only [t₁, t₂, t₃]; ring
  have hnn : 0 ≤ (t₁ * t₂ + t₂ * t₃ + t₃ * t₁ + t₁ * t₂ * t₃) / 9 := by positivity
  linarith

lemma I_face_27_F_face_eq : (I_face_27.map F_face).sum = 9/2 := by
  unfold I_face_27
  simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.map_append, List.sum_append, I_face_F_face_eq]
  norm_num

theorem I_face_27_sep_le_4 {C : List (ℝ × ((ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)))} (hC : IsConvCombSep C) :
    (I_face_27.map (evalConvCombSep C)).sum ≤ 4 := by
  unfold I_face_27
  simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.map_append, List.sum_append]
  have h := I_face_sep_le_4_9 hC
  linarith

theorem I_face_27_rotatable_bins_ge_5 {bins : List (List Placed)}
    (hP : RotatableBinPacking I_face_27 bins) : 5 ≤ bins.length := by
  have hlb := valid3DDFF_rotatable_bin_lb F_face_valid F_face_S3Sym hP
  rw [I_face_27_F_face_eq] at hlb
  have : (4 : ℝ) < (bins.length : ℝ) := by linarith
  have hlt : 4 < bins.length := by exact_mod_cast this
  omega

/-! ### 2. The 24-Point Face-Core Voxel Measure `O24` (`F_face24`, Ratio `32/27 ≈ 1.1852`) -/

def blockX (c : ℝ) : List (ℝ × (ℝ × ℝ × ℝ)) :=
  [(1/24, (c, 2/5, 2/5)), (1/24, (c, 2/5, 3/5)), (1/24, (c, 3/5, 2/5)), (1/24, (c, 3/5, 3/5))]

def blockY (c : ℝ) : List (ℝ × (ℝ × ℝ × ℝ)) :=
  [(1/24, (2/5, c, 2/5)), (1/24, (2/5, c, 3/5)), (1/24, (3/5, c, 2/5)), (1/24, (3/5, c, 3/5))]

def blockZ (c : ℝ) : List (ℝ × (ℝ × ℝ × ℝ)) :=
  [(1/24, (2/5, 2/5, c)), (1/24, (2/5, 3/5, c)), (1/24, (3/5, 2/5, c)), (1/24, (3/5, 3/5, c))]

private def evalPts (L : List (ℝ × (ℝ × ℝ × ℝ))) (p : Placed) : ℝ :=
  (L.map (fun pw => @ite ℝ (InOpenBox p pw.2) (Classical.propDecidable _) pw.1 0)).sum

private lemma evalPts_nonneg (L : List (ℝ × (ℝ × ℝ × ℝ))) (hnn : ∀ pw ∈ L, 0 ≤ pw.1) (p : Placed) :
    0 ≤ evalPts L p := by
  unfold evalPts
  apply sum_map_nonneg
  intro pw hpw
  split_ifs
  · exact hnn pw hpw
  · linarith

private lemma blockX_nonneg (c : ℝ) : ∀ pw ∈ blockX c, 0 ≤ pw.1 := by
  intro pw hpw; unfold blockX at hpw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpw
  rcases hpw with rfl | rfl | rfl | rfl <;> norm_num

private lemma blockY_nonneg (c : ℝ) : ∀ pw ∈ blockY c, 0 ≤ pw.1 := by
  intro pw hpw; unfold blockY at hpw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpw
  rcases hpw with rfl | rfl | rfl | rfl <;> norm_num

private lemma blockZ_nonneg (c : ℝ) : ∀ pw ∈ blockZ c, 0 ≤ pw.1 := by
  intro pw hpw; unfold blockZ at hpw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpw
  rcases hpw with rfl | rfl | rfl | rfl <;> norm_num

/-- The 24 face-core points on the `4 × 4 × 4` strict grid (`P = {1/5, 2/5, 3/5, 4/5}`), each weight `1/24`. -/
def O24 : PointMeasure where
  pts := blockX (1/5) ++ blockX (4/5) ++ blockY (1/5) ++ blockY (4/5) ++ blockZ (1/5) ++ blockZ (4/5)
  hnonneg := by
    intro pw hpw
    simp only [List.mem_append] at hpw
    rcases hpw with (((((h | h) | h) | h) | h) | h)
    · exact blockX_nonneg _ _ h
    · exact blockX_nonneg _ _ h
    · exact blockY_nonneg _ _ h
    · exact blockY_nonneg _ _ h
    · exact blockZ_nonneg _ _ h
    · exact blockZ_nonneg _ _ h
  hsum := by
    simp only [List.map_append, List.sum_append, blockX, blockY, blockZ, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    norm_num

lemma F_face24_S3Sym : IsS3Sym F_face24 := by
  have swap_hd : ∀ x y z : ℝ, F_face24 ⟨x, y, z⟩ = F_face24 ⟨x, z, y⟩ := by
    intro x y z; unfold F_face24; congr 1; apply propext
    constructor <;> intro h <;> rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1, h3, h2⟩
    · exact Or.inr (Or.inr ⟨h1, h3, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h3, h2⟩)
    · exact Or.inl ⟨h1, h3, h2⟩
    · exact Or.inr (Or.inr ⟨h1, h3, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h3, h2⟩)
  have swap_wh : ∀ x y z : ℝ, F_face24 ⟨x, y, z⟩ = F_face24 ⟨y, x, z⟩ := by
    intro x y z; unfold F_face24; congr 1; apply propext
    constructor <;> intro h <;> rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl ⟨h2, h1, h3⟩)
    · exact Or.inl ⟨h2, h1, h3⟩
    · exact Or.inr (Or.inr ⟨h2, h1, h3⟩)
    · exact Or.inr (Or.inl ⟨h2, h1, h3⟩)
    · exact Or.inl ⟨h2, h1, h3⟩
    · exact Or.inr (Or.inr ⟨h2, h1, h3⟩)
  intro b b' hrot
  rcases hrot with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact (swap_hd b.w b.h b.d).symm
  · exact (swap_wh b.w b.h b.d).symm
  · exact (swap_hd b.h b.d b.w).trans (swap_wh b.h b.w b.d)
  · exact (swap_wh b.d b.w b.h).trans (swap_hd b.w b.d b.h)
  · exact ((swap_wh b.d b.h b.w).trans (swap_hd b.h b.d b.w)).trans (swap_wh b.h b.w b.d)

private lemma interval_hits_2_3_and_edge5 {x w : ℝ} (hx : 0 ≤ x) (hxw : x + w ≤ 1) (hw : 3/5 < w) :
    (x < 2/5 ∧ 2/5 < x + w) ∧ (x < 3/5 ∧ 3/5 < x + w) ∧
    ((x < 1/5 ∧ 1/5 < x + w) ∨ (x < 4/5 ∧ 4/5 < x + w)) := by
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
  by_cases h : x < 1/5
  · exact Or.inl ⟨h, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩

private lemma interval_hits_grid5 {x w : ℝ} (hx : 0 ≤ x) (hxw : x + w ≤ 1) (hw : 1/5 < w) :
    (x < 1/5 ∧ 1/5 < x + w) ∨ (x < 2/5 ∧ 2/5 < x + w) ∨
    (x < 3/5 ∧ 3/5 < x + w) ∨ (x < 4/5 ∧ 4/5 < x + w) := by
  by_cases h1 : x < 1/5
  · exact Or.inl ⟨h1, by linarith⟩
  · by_cases h2 : x < 2/5
    · exact Or.inr (Or.inl ⟨h2, by linarith⟩)
    · by_cases h3 : x < 3/5
      · exact Or.inr (Or.inr (Or.inl ⟨h3, by linarith⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))

private lemma ite_nonneg_24 (P : Prop) : 0 ≤ @ite ℝ P (Classical.propDecidable _) (1/24) 0 := by
  split_ifs <;> norm_num

private lemma eval_blockX_4 {p : Placed} {c : ℝ}
    (hx : p.x < c ∧ c < p.x + p.box.w)
    (hy2 : p.y < 2/5 ∧ 2/5 < p.y + p.box.h) (hy3 : p.y < 3/5 ∧ 3/5 < p.y + p.box.h)
    (hz2 : p.z < 2/5 ∧ 2/5 < p.z + p.box.d) (hz3 : p.z < 3/5 ∧ 3/5 < p.z + p.box.d) :
    (1/6 : ℝ) ≤ evalPts (blockX c) p := by
  unfold evalPts blockX
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [@ite_true_of _ _ (Classical.propDecidable _) _ _ ⟨hx.1, hx.2, hy2.1, hy2.2, hz2.1, hz2.2⟩,
      @ite_true_of _ _ (Classical.propDecidable _) _ _ ⟨hx.1, hx.2, hy2.1, hy2.2, hz3.1, hz3.2⟩,
      @ite_true_of _ _ (Classical.propDecidable _) _ _ ⟨hx.1, hx.2, hy3.1, hy3.2, hz2.1, hz2.2⟩,
      @ite_true_of _ _ (Classical.propDecidable _) _ _ ⟨hx.1, hx.2, hy3.1, hy3.2, hz3.1, hz3.2⟩]
  norm_num

private lemma eval_blockY_4 {p : Placed} {c : ℝ}
    (hx2 : p.x < 2/5 ∧ 2/5 < p.x + p.box.w) (hx3 : p.x < 3/5 ∧ 3/5 < p.x + p.box.w)
    (hy : p.y < c ∧ c < p.y + p.box.h)
    (hz2 : p.z < 2/5 ∧ 2/5 < p.z + p.box.d) (hz3 : p.z < 3/5 ∧ 3/5 < p.z + p.box.d) :
    (1/6 : ℝ) ≤ evalPts (blockY c) p := by
  unfold evalPts blockY
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [@ite_true_of _ _ (Classical.propDecidable _) _ _ ⟨hx2.1, hx2.2, hy.1, hy.2, hz2.1, hz2.2⟩,
      @ite_true_of _ _ (Classical.propDecidable _) _ _ ⟨hx2.1, hx2.2, hy.1, hy.2, hz3.1, hz3.2⟩,
      @ite_true_of _ _ (Classical.propDecidable _) _ _ ⟨hx3.1, hx3.2, hy.1, hy.2, hz2.1, hz2.2⟩,
      @ite_true_of _ _ (Classical.propDecidable _) _ _ ⟨hx3.1, hx3.2, hy.1, hy.2, hz3.1, hz3.2⟩]
  norm_num

private lemma eval_blockZ_4 {p : Placed} {c : ℝ}
    (hx2 : p.x < 2/5 ∧ 2/5 < p.x + p.box.w) (hx3 : p.x < 3/5 ∧ 3/5 < p.x + p.box.w)
    (hy2 : p.y < 2/5 ∧ 2/5 < p.y + p.box.h) (hy3 : p.y < 3/5 ∧ 3/5 < p.y + p.box.h)
    (hz : p.z < c ∧ c < p.z + p.box.d) :
    (1/6 : ℝ) ≤ evalPts (blockZ c) p := by
  unfold evalPts blockZ
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [@ite_true_of _ _ (Classical.propDecidable _) _ _ ⟨hx2.1, hx2.2, hy2.1, hy2.2, hz.1, hz.2⟩,
      @ite_true_of _ _ (Classical.propDecidable _) _ _ ⟨hx2.1, hx2.2, hy3.1, hy3.2, hz.1, hz.2⟩,
      @ite_true_of _ _ (Classical.propDecidable _) _ _ ⟨hx3.1, hx3.2, hy2.1, hy2.2, hz.1, hz.2⟩,
      @ite_true_of _ _ (Classical.propDecidable _) _ _ ⟨hx3.1, hx3.2, hy3.1, hy3.2, hz.1, hz.2⟩]
  norm_num

private lemma eval_blockX_2y {p : Placed} {c : ℝ}
    (hx : p.x < c ∧ c < p.x + p.box.w)
    (hy : (p.y < 2/5 ∧ 2/5 < p.y + p.box.h) ∨ (p.y < 3/5 ∧ 3/5 < p.y + p.box.h))
    (hz2 : p.z < 2/5 ∧ 2/5 < p.z + p.box.d) (hz3 : p.z < 3/5 ∧ 3/5 < p.z + p.box.d) :
    (1/12 : ℝ) ≤ evalPts (blockX c) p := by
  unfold evalPts blockX
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rcases hy with hy2 | hy3
  · rw [@ite_true_of _ _ (Classical.propDecidable _) _ _ ⟨hx.1, hx.2, hy2.1, hy2.2, hz2.1, hz2.2⟩,
        @ite_true_of _ _ (Classical.propDecidable _) _ _ ⟨hx.1, hx.2, hy2.1, hy2.2, hz3.1, hz3.2⟩]
    linarith [ite_nonneg_24 (InOpenBox p (c, 3/5, 2/5)), ite_nonneg_24 (InOpenBox p (c, 3/5, 3/5))]
  · have a1 : InOpenBox p (c, 3/5, 2/5) := ⟨hx.1, hx.2, hy3.1, hy3.2, hz2.1, hz2.2⟩
    have a2 : InOpenBox p (c, 3/5, 3/5) := ⟨hx.1, hx.2, hy3.1, hy3.2, hz3.1, hz3.2⟩
    rw [@ite_true_of _ _ (Classical.propDecidable _) _ _ a1, @ite_true_of _ _ (Classical.propDecidable _) _ _ a2]
    linarith [ite_nonneg_24 (InOpenBox p (c, 2/5, 2/5)), ite_nonneg_24 (InOpenBox p (c, 2/5, 3/5))]

private lemma eval_blockX_2z {p : Placed} {c : ℝ}
    (hx : p.x < c ∧ c < p.x + p.box.w)
    (hy2 : p.y < 2/5 ∧ 2/5 < p.y + p.box.h) (hy3 : p.y < 3/5 ∧ 3/5 < p.y + p.box.h)
    (hz : (p.z < 2/5 ∧ 2/5 < p.z + p.box.d) ∨ (p.z < 3/5 ∧ 3/5 < p.z + p.box.d)) :
    (1/12 : ℝ) ≤ evalPts (blockX c) p := by
  unfold evalPts blockX
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rcases hz with hz2 | hz3
  · have a1 : InOpenBox p (c, 2/5, 2/5) := ⟨hx.1, hx.2, hy2.1, hy2.2, hz2.1, hz2.2⟩
    have a2 : InOpenBox p (c, 3/5, 2/5) := ⟨hx.1, hx.2, hy3.1, hy3.2, hz2.1, hz2.2⟩
    rw [@ite_true_of _ _ (Classical.propDecidable _) _ _ a1, @ite_true_of _ _ (Classical.propDecidable _) _ _ a2]
    linarith [ite_nonneg_24 (InOpenBox p (c, 2/5, 3/5)), ite_nonneg_24 (InOpenBox p (c, 3/5, 3/5))]
  · have a1 : InOpenBox p (c, 2/5, 3/5) := ⟨hx.1, hx.2, hy2.1, hy2.2, hz3.1, hz3.2⟩
    have a2 : InOpenBox p (c, 3/5, 3/5) := ⟨hx.1, hx.2, hy3.1, hy3.2, hz3.1, hz3.2⟩
    rw [@ite_true_of _ _ (Classical.propDecidable _) _ _ a1, @ite_true_of _ _ (Classical.propDecidable _) _ _ a2]
    linarith [ite_nonneg_24 (InOpenBox p (c, 2/5, 2/5)), ite_nonneg_24 (InOpenBox p (c, 3/5, 2/5))]

private lemma eval_blockY_2x {p : Placed} {c : ℝ}
    (hx : (p.x < 2/5 ∧ 2/5 < p.x + p.box.w) ∨ (p.x < 3/5 ∧ 3/5 < p.x + p.box.w))
    (hy : p.y < c ∧ c < p.y + p.box.h)
    (hz2 : p.z < 2/5 ∧ 2/5 < p.z + p.box.d) (hz3 : p.z < 3/5 ∧ 3/5 < p.z + p.box.d) :
    (1/12 : ℝ) ≤ evalPts (blockY c) p := by
  unfold evalPts blockY
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rcases hx with hx2 | hx3
  · rw [@ite_true_of _ _ (Classical.propDecidable _) _ _ ⟨hx2.1, hx2.2, hy.1, hy.2, hz2.1, hz2.2⟩,
        @ite_true_of _ _ (Classical.propDecidable _) _ _ ⟨hx2.1, hx2.2, hy.1, hy.2, hz3.1, hz3.2⟩]
    linarith [ite_nonneg_24 (InOpenBox p (3/5, c, 2/5)), ite_nonneg_24 (InOpenBox p (3/5, c, 3/5))]
  · have a1 : InOpenBox p (3/5, c, 2/5) := ⟨hx3.1, hx3.2, hy.1, hy.2, hz2.1, hz2.2⟩
    have a2 : InOpenBox p (3/5, c, 3/5) := ⟨hx3.1, hx3.2, hy.1, hy.2, hz3.1, hz3.2⟩
    rw [@ite_true_of _ _ (Classical.propDecidable _) _ _ a1, @ite_true_of _ _ (Classical.propDecidable _) _ _ a2]
    linarith [ite_nonneg_24 (InOpenBox p (2/5, c, 2/5)), ite_nonneg_24 (InOpenBox p (2/5, c, 3/5))]

private lemma eval_blockY_2z {p : Placed} {c : ℝ}
    (hx2 : p.x < 2/5 ∧ 2/5 < p.x + p.box.w) (hx3 : p.x < 3/5 ∧ 3/5 < p.x + p.box.w)
    (hy : p.y < c ∧ c < p.y + p.box.h)
    (hz : (p.z < 2/5 ∧ 2/5 < p.z + p.box.d) ∨ (p.z < 3/5 ∧ 3/5 < p.z + p.box.d)) :
    (1/12 : ℝ) ≤ evalPts (blockY c) p := by
  unfold evalPts blockY
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rcases hz with hz2 | hz3
  · have a1 : InOpenBox p (2/5, c, 2/5) := ⟨hx2.1, hx2.2, hy.1, hy.2, hz2.1, hz2.2⟩
    have a2 : InOpenBox p (3/5, c, 2/5) := ⟨hx3.1, hx3.2, hy.1, hy.2, hz2.1, hz2.2⟩
    rw [@ite_true_of _ _ (Classical.propDecidable _) _ _ a1, @ite_true_of _ _ (Classical.propDecidable _) _ _ a2]
    linarith [ite_nonneg_24 (InOpenBox p (2/5, c, 3/5)), ite_nonneg_24 (InOpenBox p (3/5, c, 3/5))]
  · have a1 : InOpenBox p (2/5, c, 3/5) := ⟨hx2.1, hx2.2, hy.1, hy.2, hz3.1, hz3.2⟩
    have a2 : InOpenBox p (3/5, c, 3/5) := ⟨hx3.1, hx3.2, hy.1, hy.2, hz3.1, hz3.2⟩
    rw [@ite_true_of _ _ (Classical.propDecidable _) _ _ a1, @ite_true_of _ _ (Classical.propDecidable _) _ _ a2]
    linarith [ite_nonneg_24 (InOpenBox p (2/5, c, 2/5)), ite_nonneg_24 (InOpenBox p (3/5, c, 2/5))]

private lemma eval_blockZ_2x {p : Placed} {c : ℝ}
    (hx : (p.x < 2/5 ∧ 2/5 < p.x + p.box.w) ∨ (p.x < 3/5 ∧ 3/5 < p.x + p.box.w))
    (hy2 : p.y < 2/5 ∧ 2/5 < p.y + p.box.h) (hy3 : p.y < 3/5 ∧ 3/5 < p.y + p.box.h)
    (hz : p.z < c ∧ c < p.z + p.box.d) :
    (1/12 : ℝ) ≤ evalPts (blockZ c) p := by
  unfold evalPts blockZ
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rcases hx with hx2 | hx3
  · rw [@ite_true_of _ _ (Classical.propDecidable _) _ _ ⟨hx2.1, hx2.2, hy2.1, hy2.2, hz.1, hz.2⟩,
        @ite_true_of _ _ (Classical.propDecidable _) _ _ ⟨hx2.1, hx2.2, hy3.1, hy3.2, hz.1, hz.2⟩]
    linarith [ite_nonneg_24 (InOpenBox p (3/5, 2/5, c)), ite_nonneg_24 (InOpenBox p (3/5, 3/5, c))]
  · have a1 : InOpenBox p (3/5, 2/5, c) := ⟨hx3.1, hx3.2, hy2.1, hy2.2, hz.1, hz.2⟩
    have a2 : InOpenBox p (3/5, 3/5, c) := ⟨hx3.1, hx3.2, hy3.1, hy3.2, hz.1, hz.2⟩
    rw [@ite_true_of _ _ (Classical.propDecidable _) _ _ a1, @ite_true_of _ _ (Classical.propDecidable _) _ _ a2]
    linarith [ite_nonneg_24 (InOpenBox p (2/5, 2/5, c)), ite_nonneg_24 (InOpenBox p (2/5, 3/5, c))]

private lemma eval_blockZ_2y {p : Placed} {c : ℝ}
    (hx2 : p.x < 2/5 ∧ 2/5 < p.x + p.box.w) (hx3 : p.x < 3/5 ∧ 3/5 < p.x + p.box.w)
    (hy : (p.y < 2/5 ∧ 2/5 < p.y + p.box.h) ∨ (p.y < 3/5 ∧ 3/5 < p.y + p.box.h))
    (hz : p.z < c ∧ c < p.z + p.box.d) :
    (1/12 : ℝ) ≤ evalPts (blockZ c) p := by
  unfold evalPts blockZ
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rcases hy with hy2 | hy3
  · have a1 : InOpenBox p (2/5, 2/5, c) := ⟨hx2.1, hx2.2, hy2.1, hy2.2, hz.1, hz.2⟩
    have a2 : InOpenBox p (3/5, 2/5, c) := ⟨hx3.1, hx3.2, hy2.1, hy2.2, hz.1, hz.2⟩
    rw [@ite_true_of _ _ (Classical.propDecidable _) _ _ a1, @ite_true_of _ _ (Classical.propDecidable _) _ _ a2]
    linarith [ite_nonneg_24 (InOpenBox p (2/5, 3/5, c)), ite_nonneg_24 (InOpenBox p (3/5, 3/5, c))]
  · have a1 : InOpenBox p (2/5, 3/5, c) := ⟨hx2.1, hx2.2, hy3.1, hy3.2, hz.1, hz.2⟩
    have a2 : InOpenBox p (3/5, 3/5, c) := ⟨hx3.1, hx3.2, hy3.1, hy3.2, hz.1, hz.2⟩
    rw [@ite_true_of _ _ (Classical.propDecidable _) _ _ a1, @ite_true_of _ _ (Classical.propDecidable _) _ _ a2]
    linarith [ite_nonneg_24 (InOpenBox p (2/5, 2/5, c)), ite_nonneg_24 (InOpenBox p (3/5, 2/5, c))]

private lemma O24_evalBox_eq (p : Placed) :
    O24.evalBox p =
      evalPts (blockX (1/5)) p + evalPts (blockX (4/5)) p +
      evalPts (blockY (1/5)) p + evalPts (blockY (4/5)) p +
      evalPts (blockZ (1/5)) p + evalPts (blockZ (4/5)) p := by
  unfold PointMeasure.evalBox O24 evalPts
  simp only [List.map_append, List.sum_append]

/-- `F_face24` is induced by the 24-point face-core measure `O24` (every placement hits ≥ 4 of 24 points!). -/
theorem F_face24_measureInduced : IsMeasureInducedBy F_face24 (CubeMeasure.ofPointMeasure O24) := by
  refine ⟨?_, ?_⟩
  · intro b; unfold F_face24; split_ifs <;> norm_num
  · intro p hp
    unfold F_face24
    split_ifs with hcond
    · change (1/6 : ℝ) ≤ O24.evalBox p
      rw [O24_evalBox_eq]
      have nx1 := evalPts_nonneg _ (blockX_nonneg (1/5)) p
      have nx4 := evalPts_nonneg _ (blockX_nonneg (4/5)) p
      have ny1 := evalPts_nonneg _ (blockY_nonneg (1/5)) p
      have ny4 := evalPts_nonneg _ (blockY_nonneg (4/5)) p
      have nz1 := evalPts_nonneg _ (blockZ_nonneg (1/5)) p
      have nz4 := evalPts_nonneg _ (blockZ_nonneg (4/5)) p
      rcases hcond with ⟨hw, hh, hd⟩ | ⟨hw, hh, hd⟩ | ⟨hw, hh, hd⟩
      · obtain ⟨hy2, hy3, hye⟩ := interval_hits_2_3_and_edge5 hp.2.2.2.2.1 hp.2.2.2.2.2.2.2.1 hh
        obtain ⟨hz2, hz3, hze⟩ := interval_hits_2_3_and_edge5 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2 hd
        rcases interval_hits_grid5 hp.2.2.2.1 hp.2.2.2.2.2.2.1 hw with hx1 | hx2 | hx3 | hx4
        · linarith [eval_blockX_4 hx1 hy2 hy3 hz2 hz3]
        · rcases hye with hy1 | hy4 <;> rcases hze with hz1 | hz4
          · linarith [eval_blockY_2x (Or.inl hx2) hy1 hz2 hz3, eval_blockZ_2x (Or.inl hx2) hy2 hy3 hz1]
          · linarith [eval_blockY_2x (Or.inl hx2) hy1 hz2 hz3, eval_blockZ_2x (Or.inl hx2) hy2 hy3 hz4]
          · linarith [eval_blockY_2x (Or.inl hx2) hy4 hz2 hz3, eval_blockZ_2x (Or.inl hx2) hy2 hy3 hz1]
          · linarith [eval_blockY_2x (Or.inl hx2) hy4 hz2 hz3, eval_blockZ_2x (Or.inl hx2) hy2 hy3 hz4]
        · rcases hye with hy1 | hy4 <;> rcases hze with hz1 | hz4
          · linarith [eval_blockY_2x (Or.inr hx3) hy1 hz2 hz3, eval_blockZ_2x (Or.inr hx3) hy2 hy3 hz1]
          · linarith [eval_blockY_2x (Or.inr hx3) hy1 hz2 hz3, eval_blockZ_2x (Or.inr hx3) hy2 hy3 hz4]
          · linarith [eval_blockY_2x (Or.inr hx3) hy4 hz2 hz3, eval_blockZ_2x (Or.inr hx3) hy2 hy3 hz1]
          · linarith [eval_blockY_2x (Or.inr hx3) hy4 hz2 hz3, eval_blockZ_2x (Or.inr hx3) hy2 hy3 hz4]
        · linarith [eval_blockX_4 hx4 hy2 hy3 hz2 hz3]
      · obtain ⟨hx2, hx3, hxe⟩ := interval_hits_2_3_and_edge5 hp.2.2.2.1 hp.2.2.2.2.2.2.1 hw
        obtain ⟨hz2, hz3, hze⟩ := interval_hits_2_3_and_edge5 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2 hd
        rcases interval_hits_grid5 hp.2.2.2.2.1 hp.2.2.2.2.2.2.2.1 hh with hy1 | hy2 | hy3 | hy4
        · linarith [eval_blockY_4 hx2 hx3 hy1 hz2 hz3]
        · rcases hxe with hx1 | hx4 <;> rcases hze with hz1 | hz4
          · linarith [eval_blockX_2y hx1 (Or.inl hy2) hz2 hz3, eval_blockZ_2y hx2 hx3 (Or.inl hy2) hz1]
          · linarith [eval_blockX_2y hx1 (Or.inl hy2) hz2 hz3, eval_blockZ_2y hx2 hx3 (Or.inl hy2) hz4]
          · linarith [eval_blockX_2y hx4 (Or.inl hy2) hz2 hz3, eval_blockZ_2y hx2 hx3 (Or.inl hy2) hz1]
          · linarith [eval_blockX_2y hx4 (Or.inl hy2) hz2 hz3, eval_blockZ_2y hx2 hx3 (Or.inl hy2) hz4]
        · rcases hxe with hx1 | hx4 <;> rcases hze with hz1 | hz4
          · linarith [eval_blockX_2y hx1 (Or.inr hy3) hz2 hz3, eval_blockZ_2y hx2 hx3 (Or.inr hy3) hz1]
          · linarith [eval_blockX_2y hx1 (Or.inr hy3) hz2 hz3, eval_blockZ_2y hx2 hx3 (Or.inr hy3) hz4]
          · linarith [eval_blockX_2y hx4 (Or.inr hy3) hz2 hz3, eval_blockZ_2y hx2 hx3 (Or.inr hy3) hz1]
          · linarith [eval_blockX_2y hx4 (Or.inr hy3) hz2 hz3, eval_blockZ_2y hx2 hx3 (Or.inr hy3) hz4]
        · linarith [eval_blockY_4 hx2 hx3 hy4 hz2 hz3]
      · obtain ⟨hx2, hx3, hxe⟩ := interval_hits_2_3_and_edge5 hp.2.2.2.1 hp.2.2.2.2.2.2.1 hw
        obtain ⟨hy2, hy3, hye⟩ := interval_hits_2_3_and_edge5 hp.2.2.2.2.1 hp.2.2.2.2.2.2.2.1 hh
        rcases interval_hits_grid5 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2 hd with hz1 | hz2 | hz3 | hz4
        · linarith [eval_blockZ_4 hx2 hx3 hy2 hy3 hz1]
        · rcases hxe with hx1 | hx4 <;> rcases hye with hy1 | hy4
          · linarith [eval_blockX_2z hx1 hy2 hy3 (Or.inl hz2), eval_blockY_2z hx2 hx3 hy1 (Or.inl hz2)]
          · linarith [eval_blockX_2z hx1 hy2 hy3 (Or.inl hz2), eval_blockY_2z hx2 hx3 hy4 (Or.inl hz2)]
          · linarith [eval_blockX_2z hx4 hy2 hy3 (Or.inl hz2), eval_blockY_2z hx2 hx3 hy1 (Or.inl hz2)]
          · linarith [eval_blockX_2z hx4 hy2 hy3 (Or.inl hz2), eval_blockY_2z hx2 hx3 hy4 (Or.inl hz2)]
        · rcases hxe with hx1 | hx4 <;> rcases hye with hy1 | hy4
          · linarith [eval_blockX_2z hx1 hy2 hy3 (Or.inr hz3), eval_blockY_2z hx2 hx3 hy1 (Or.inr hz3)]
          · linarith [eval_blockX_2z hx1 hy2 hy3 (Or.inr hz3), eval_blockY_2z hx2 hx3 hy4 (Or.inr hz3)]
          · linarith [eval_blockX_2z hx4 hy2 hy3 (Or.inr hz3), eval_blockY_2z hx2 hx3 hy1 (Or.inr hz3)]
          · linarith [eval_blockX_2z hx4 hy2 hy3 (Or.inr hz3), eval_blockY_2z hx2 hx3 hy4 (Or.inr hz3)]
        · linarith [eval_blockZ_4 hx2 hx3 hy2 hy3 hz4]
    · exact (CubeMeasure.ofPointMeasure O24).hnonneg p

theorem F_face24_valid : Valid3DDFF F_face24 :=
  valid3DDFF_of_measureInduced F_face24_measureInduced

lemma I_24_F_face24_eq : (I_24.map F_face24).sum = 1/2 := by
  unfold I_24 F_face24
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [ite_true_of (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩)]
  rw [ite_true_of (Or.inr (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩))]
  rw [ite_true_of (Or.inr (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩))]
  norm_num

/-- **Theorem (Tier 1 ⊊ Tier 2, Ratio `32/27 ≈ 1.1852`):**
Every finite convex combination of continuous separable 1D-product DFFs scores `≤ 27/64` on `I_24`,
whereas `F_face24` achieves `1/2 = (32/27) · (27/64)`. -/
theorem I_24_sep_le_27_64 {C : List (ℝ × ((ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)))} (hC : IsConvCombSep C) :
    (I_24.map (evalConvCombSep C)).sum ≤ 27/64 := by
  apply convCombSep_sum_le hC
  intro u₁ u₂ u₃ hu₁ hu₂ hu₃
  unfold I_24 prodDFF
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [ite_true_of (by norm_num), ite_true_of (by norm_num), ite_true_of (by norm_num)]
  have h1a : 0 ≤ u₁ (21/100) := hu₁.1 _ (by norm_num) (by norm_num)
  have h2a : 0 ≤ u₂ (21/100) := hu₂.1 _ (by norm_num) (by norm_num)
  have h3a : 0 ≤ u₃ (21/100) := hu₃.1 _ (by norm_num) (by norm_num)
  have h1b : 0 ≤ u₁ (67/100) := hu₁.1 _ (by norm_num) (by norm_num)
  have h2b : 0 ≤ u₂ (67/100) := hu₂.1 _ (by norm_num) (by norm_num)
  have h3b : 0 ≤ u₃ (67/100) := hu₃.1 _ (by norm_num) (by norm_num)
  have h1_4 : 4 * u₁ (21/100) ≤ 1 := by
    have := hu₁.2 [21/100, 21/100, 21/100, 21/100]
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num) (by norm_num)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this; linarith
  have h2_4 : 4 * u₂ (21/100) ≤ 1 := by
    have := hu₂.2 [21/100, 21/100, 21/100, 21/100]
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num) (by norm_num)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this; linarith
  have h3_4 : 4 * u₃ (21/100) ≤ 1 := by
    have := hu₃.2 [21/100, 21/100, 21/100, 21/100]
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num) (by norm_num)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this; linarith
  have h1_ab : u₁ (21/100) + u₁ (67/100) ≤ 1 := by
    have := hu₁.2 [21/100, 67/100]
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> norm_num) (by norm_num)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this; linarith
  have h2_ab : u₂ (21/100) + u₂ (67/100) ≤ 1 := by
    have := hu₂.2 [21/100, 67/100]
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> norm_num) (by norm_num)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this; linarith
  have h3_ab : u₃ (21/100) + u₃ (67/100) ≤ 1 := by
    have := hu₃.2 [21/100, 67/100]
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> norm_num) (by norm_num)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this; linarith
  set a₁ := u₁ (21/100); set a₂ := u₂ (21/100); set a₃ := u₃ (21/100)
  set b₁ := u₁ (67/100); set b₂ := u₂ (67/100); set b₃ := u₃ (67/100)
  have hstep1 : a₁ * b₂ * b₃ + b₁ * a₂ * b₃ + b₁ * b₂ * a₃ ≤
      a₁ * (1 - a₂) * (1 - a₃) + (1 - a₁) * a₂ * (1 - a₃) + (1 - a₁) * (1 - a₂) * a₃ := by
    have hbb1 : b₂ * b₃ ≤ (1 - a₂) * (1 - a₃) := by nlinarith
    have hbb2 : b₁ * b₃ ≤ (1 - a₁) * (1 - a₃) := by nlinarith
    have hbb3 : b₁ * b₂ ≤ (1 - a₁) * (1 - a₂) := by nlinarith
    have p1 : a₁ * (b₂ * b₃) ≤ a₁ * ((1 - a₂) * (1 - a₃)) := mul_le_mul_of_nonneg_left hbb1 h1a
    have p2 : a₂ * (b₁ * b₃) ≤ a₂ * ((1 - a₁) * (1 - a₃)) := mul_le_mul_of_nonneg_left hbb2 h2a
    have p3 : a₃ * (b₁ * b₂) ≤ a₃ * ((1 - a₁) * (1 - a₂)) := mul_le_mul_of_nonneg_left hbb3 h3a
    linarith
  set t₁ := 1 - 4 * a₁; set t₂ := 1 - 4 * a₂; set t₃ := 1 - 4 * a₃
  have ht1 : 0 ≤ t₁ := by linarith
  have ht2 : 0 ≤ t₂ := by linarith
  have ht3 : 0 ≤ t₃ := by linarith
  have hid : (27/64 : ℝ) - (a₁ * (1 - a₂) * (1 - a₃) + (1 - a₁) * a₂ * (1 - a₃) + (1 - a₁) * (1 - a₂) * a₃) =
      (3 * (t₁ + t₂ + t₃) + 5 * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁) + 3 * t₁ * t₂ * t₃) / 64 := by
    simp only [t₁, t₂, t₃]; ring
  have hnn : 0 ≤ (3 * (t₁ + t₂ + t₃) + 5 * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁) + 3 * t₁ * t₂ * t₃) / 64 := by
    positivity
  linarith

end NonSep3DDFF
