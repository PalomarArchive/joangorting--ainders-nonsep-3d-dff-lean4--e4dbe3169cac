/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under Apache-2.0 license.
-/
module

public import NonSep3DDFF.LiftingOperator
public import NonSep3DDFF.VoxelMeasure

/-!
# Tier 2 ⊊ Tier 3: Canonical Non-Voxel 3D-DFF `F*` Strictly Separating Tier 3 from
# Tier 1 (Separable 1D-Product DFFs) and Tier 2 (CubeMeasure / Borel-Measure 3D-DFFs)

Proves two strict-separation theorems over `ℝ`:
1. **5-Item MPV Instance `Istar`:**
   - `F*` evaluates to `5/2`, certifying `≥ 3` bins for BOTH fixed-orientation AND 90°-rotatable
     packings (and we construct an explicit valid 3-bin packing, proving `OPT(Istar) = 3`).
   - EVERY finite convex combination of continuous separable 1D-product DFFs scores `≤ 2`.
   - EVERY measure-induced 3D-DFF `IsMeasureInducedBy F M` (including EVERY discrete voxel measure
     on EVERY grid `M ≥ 1` AND EVERY Borel probability measure on `ℝ³` with `μ(ℝ³) ≤ 1`) scores `≤ 2`.
2. **33-Item MPV Instance `Istar712` (`7L + 7B + 7N + 12T`):**
   - `F*` evaluates to `33/2`, certifying `≥ 17` bins (matching an explicit valid 17-bin packing).
   - EVERY convex combination of separable 1D-product DFFs AND EVERY Borel/voxel-measure 3D-DFF
     scores `≤ 12`, yielding an exact `11/8 = 1.375` (`+37.5%`) strict separation ratio!
-/

@[expose] public section

noncomputable section

namespace NonSep3DDFF

/-! ### Canonical MPV-Type Items (`L, B, N` in MPV Types 1–3; `T` in MPV Type 4) -/

lemma Fstar_boxL : Fstar boxL = 1/2 := by
  unfold Fstar PhiGuarded Phi uThird boxL
  rw [ite_true_of ⟨by norm_num, by norm_num, by norm_num⟩]
  rw [ite_false_of (by intro h; linarith [h.1])]
  rw [ite_false_of (by intro h; linarith [h.1])]
  rw [ite_true_of ⟨by norm_num, by norm_num, by norm_num⟩]
  rw [ite_true_of (by norm_num)]

lemma Fstar_boxB : Fstar boxB = 1/2 := by
  unfold Fstar PhiGuarded Phi uThird boxB
  rw [ite_true_of ⟨by norm_num, by norm_num, by norm_num⟩]
  rw [ite_false_of (by intro h; linarith [h.2.1])]
  rw [ite_false_of (by intro h; linarith [h.2.1])]
  rw [ite_false_of (by intro h; linarith [h.2.1])]
  rw [ite_true_of ⟨by norm_num, by norm_num, by norm_num⟩]
  rw [ite_true_of (by norm_num)]

lemma Fstar_boxN : Fstar boxN = 1/2 := by
  unfold Fstar PhiGuarded Phi uThird boxN
  rw [ite_true_of ⟨by norm_num, by norm_num, by norm_num⟩]
  rw [ite_false_of (by intro h; linarith [h.2.2])]
  rw [ite_false_of (by intro h; linarith [h.2.2])]
  rw [ite_false_of (by intro h; linarith [h.2.2])]
  rw [ite_false_of (by intro h; linarith [h.2.2])]
  rw [ite_true_of ⟨by norm_num, by norm_num, by norm_num⟩]
  rw [ite_true_of (by norm_num)]

lemma Fstar_boxT : Fstar boxT = 1/2 := by
  unfold Fstar PhiGuarded Phi uThird boxT
  rw [ite_true_of ⟨by norm_num, by norm_num, by norm_num⟩]
  rw [ite_false_of (by intro h; linarith [h.1])]
  rw [ite_true_of ⟨by norm_num, by norm_num, by norm_num⟩]
  rw [ite_true_of (by norm_num)]
  simp

theorem Istar_Fstar_eq : (Istar.map Fstar).sum = 5/2 := by
  unfold Istar
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fstar_boxL, Fstar_boxB, Fstar_boxN, Fstar_boxT]
  norm_num

theorem Istar_fixed_bins_ge_3 {bins : List (List Placed)} (hP : FixedBinPacking Istar bins) :
    3 ≤ bins.length := by
  have hlb := valid3DDFF_fixed_bin_lb Fstar_valid hP
  rw [Istar_Fstar_eq] at hlb
  have : (2 : ℝ) < (bins.length : ℝ) := by linarith
  have hlt : 2 < bins.length := by exact_mod_cast this
  omega

theorem Istar_rotatable_bins_ge_3 {bins : List (List Placed)} (hP : RotatableBinPacking Istar bins) :
    3 ≤ bins.length := by
  have hlb := valid3DDFF_rotatable_bin_lb Fstar_valid Fstar_S3Sym hP
  rw [Istar_Fstar_eq] at hlb
  have : (2 : ℝ) < (bins.length : ℝ) := by linarith
  have hlt : 2 < bins.length := by exact_mod_cast this
  omega

/-- Explicit optimal 3-bin packing of `Istar`: `{L, T}`, `{B, T}`, `{N}`. -/
def Istar_opt_bins : List (List Placed) :=
  [ [⟨boxL, 0, 0, 0⟩, ⟨boxT, 2/5, 0, 0⟩],
    [⟨boxB, 0, 0, 0⟩, ⟨boxT, 0, 2/5, 0⟩],
    [⟨boxN, 0, 0, 0⟩] ]

private lemma valid_bin_LT : ValidPacking [⟨boxL, 0, 0, 0⟩, ⟨boxT, 2/5, 0, 0⟩] := by
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · unfold Placed.InBin boxL; norm_num
    · rcases List.mem_singleton.mp hp' with rfl
      unfold Placed.InBin boxT; norm_num
  · rw [List.pairwise_cons]
    refine ⟨?_, List.pairwise_singleton _ _⟩
    intro q hq
    rcases List.mem_singleton.mp hq with rfl
    unfold Sep boxL boxT; left; norm_num

private lemma valid_bin_BT : ValidPacking [⟨boxB, 0, 0, 0⟩, ⟨boxT, 0, 2/5, 0⟩] := by
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · unfold Placed.InBin boxB; norm_num
    · rcases List.mem_singleton.mp hp' with rfl
      unfold Placed.InBin boxT; norm_num
  · rw [List.pairwise_cons]
    refine ⟨?_, List.pairwise_singleton _ _⟩
    intro q hq
    rcases List.mem_singleton.mp hq with rfl
    unfold Sep boxB boxT; right; right; left; norm_num

private lemma valid_bin_N : ValidPacking [⟨boxN, 0, 0, 0⟩] := by
  refine ⟨?_, List.pairwise_singleton _ _⟩
  intro p hp
  rcases List.mem_singleton.mp hp with rfl
  unfold Placed.InBin boxN; norm_num

private lemma valid_bin_BB : ValidPacking [⟨boxB, 0, 0, 0⟩, ⟨boxB, 0, 2/5, 0⟩] := by
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · unfold Placed.InBin boxB; norm_num
    · rcases List.mem_singleton.mp hp' with rfl
      unfold Placed.InBin boxB; norm_num
  · rw [List.pairwise_cons]
    refine ⟨?_, List.pairwise_singleton _ _⟩
    intro q hq
    rcases List.mem_singleton.mp hq with rfl
    unfold Sep boxB; right; right; left; norm_num

private lemma valid_bin_NN : ValidPacking [⟨boxN, 0, 0, 0⟩, ⟨boxN, 0, 0, 2/5⟩] := by
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · unfold Placed.InBin boxN; norm_num
    · rcases List.mem_singleton.mp hp' with rfl
      unfold Placed.InBin boxN; norm_num
  · rw [List.pairwise_cons]
    refine ⟨?_, List.pairwise_singleton _ _⟩
    intro q hq
    rcases List.mem_singleton.mp hq with rfl
    unfold Sep boxN; right; right; right; right; left; norm_num

/-- `Istar_opt_bins` is a valid 3-bin packing of `Istar`, certifying `OPT(Istar) = 3`. -/
theorem Istar_opt_valid : FixedBinPacking Istar Istar_opt_bins ∧ Istar_opt_bins.length = 3 := by
  refine ⟨⟨?_, ?_⟩, rfl⟩
  · intro B hB
    unfold Istar_opt_bins at hB
    rcases List.mem_cons.mp hB with rfl | hB
    · exact valid_bin_LT
    · rcases List.mem_cons.mp hB with rfl | hB
      · exact valid_bin_BT
      · rcases List.mem_singleton.mp hB with rfl
        exact valid_bin_N
  · unfold Istar_opt_bins Istar
    simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.append_nil]
    apply List.Perm.cons
    trans (boxB :: boxT :: boxT :: boxN :: [])
    · exact List.Perm.swap boxB boxT _
    · apply List.Perm.cons
      trans (boxT :: boxN :: boxT :: [])
      · exact List.Perm.cons _ (List.Perm.swap boxN boxT _)
      · exact List.Perm.swap boxN boxT _

/-! ### Exact Upper Bound `≤ 2` on `Istar` for ALL Separable 1D-Product DFFs (and Convex Hull) -/

private lemma sep_item_bounds {u₁ u₂ u₃ : ℝ → ℝ}
    (hu₁ : IsDFF1D u₁) (hu₂ : IsDFF1D u₂) (hu₃ : IsDFF1D u₃) :
    0 ≤ u₁ (2/5) ∧ 0 ≤ u₂ (2/5) ∧ 0 ≤ u₃ (2/5) ∧
    2 * u₁ (2/5) ≤ 1 ∧ 2 * u₂ (2/5) ≤ 1 ∧ 2 * u₃ (2/5) ≤ 1 ∧
    prodDFF (u₁, u₂, u₃) boxL ≤ u₁ (2/5) ∧
    prodDFF (u₁, u₂, u₃) boxB ≤ u₂ (2/5) ∧
    prodDFF (u₁, u₂, u₃) boxN ≤ u₃ (2/5) ∧
    prodDFF (u₁, u₂, u₃) boxT ≤ (1 - u₁ (2/5)) * (1 - u₂ (2/5)) * (1 - u₃ (2/5)) := by
  have h1a : 0 ≤ u₁ (2/5) := hu₁.1 _ (by norm_num) (by norm_num)
  have h2a : 0 ≤ u₂ (2/5) := hu₂.1 _ (by norm_num) (by norm_num)
  have h3a : 0 ≤ u₃ (2/5) := hu₃.1 _ (by norm_num) (by norm_num)
  have h1b : 0 ≤ u₁ (3/5) := hu₁.1 _ (by norm_num) (by norm_num)
  have h2b : 0 ≤ u₂ (3/5) := hu₂.1 _ (by norm_num) (by norm_num)
  have h3b : 0 ≤ u₃ (3/5) := hu₃.1 _ (by norm_num) (by norm_num)
  have h1c : 0 ≤ u₁ (9/10) := hu₁.1 _ (by norm_num) (by norm_num)
  have h2c : 0 ≤ u₂ (9/10) := hu₂.1 _ (by norm_num) (by norm_num)
  have h3c : 0 ≤ u₃ (9/10) := hu₃.1 _ (by norm_num) (by norm_num)
  have h1_2a : 2 * u₁ (2/5) ≤ 1 := by
    have := hu₁.2 [2/5, 2/5] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> norm_num) (by norm_num)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this; linarith
  have h2_2a : 2 * u₂ (2/5) ≤ 1 := by
    have := hu₂.2 [2/5, 2/5] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> norm_num) (by norm_num)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this; linarith
  have h3_2a : 2 * u₃ (2/5) ≤ 1 := by
    have := hu₃.2 [2/5, 2/5] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> norm_num) (by norm_num)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this; linarith
  have h1_ab : u₁ (2/5) + u₁ (3/5) ≤ 1 := by
    have := hu₁.2 [2/5, 3/5] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> norm_num) (by norm_num)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this; linarith
  have h2_ab : u₂ (2/5) + u₂ (3/5) ≤ 1 := by
    have := hu₂.2 [2/5, 3/5] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> norm_num) (by norm_num)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this; linarith
  have h3_ab : u₃ (2/5) + u₃ (3/5) ≤ 1 := by
    have := hu₃.2 [2/5, 3/5] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> norm_num) (by norm_num)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this; linarith
  have h1_c : u₁ (9/10) ≤ 1 := by
    have := hu₁.2 [9/10] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; norm_num) (by norm_num)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this; linarith
  have h2_c : u₂ (9/10) ≤ 1 := by
    have := hu₂.2 [9/10] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; norm_num) (by norm_num)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this; linarith
  have h3_c : u₃ (9/10) ≤ 1 := by
    have := hu₃.2 [9/10] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; norm_num) (by norm_num)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this; linarith
  refine ⟨h1a, h2a, h3a, h1_2a, h2_2a, h3_2a, ?_, ?_, ?_, ?_⟩
  · unfold prodDFF boxL; rw [ite_true_of (by norm_num)]; have : u₂ (9/10) * u₃ (9/10) ≤ 1 := by nlinarith
    nlinarith
  · unfold prodDFF boxB; rw [ite_true_of (by norm_num)]; have : u₁ (9/10) * u₃ (9/10) ≤ 1 := by nlinarith
    nlinarith
  · unfold prodDFF boxN; rw [ite_true_of (by norm_num)]; have : u₁ (9/10) * u₂ (9/10) ≤ 1 := by nlinarith
    nlinarith
  · unfold prodDFF boxT; rw [ite_true_of (by norm_num)]
    have h12 : u₁ (3/5) * u₂ (3/5) ≤ (1 - u₁ (2/5)) * (1 - u₂ (2/5)) :=
      mul_le_mul (by linarith) (by linarith) h2b (by linarith)
    exact mul_le_mul h12 (by linarith) h3b (mul_nonneg (by linarith) (by linarith))

/-- Exact algebraic Handelman bound for arbitrary continuous 1D DFFs on `Istar`. -/
theorem Istar_sep_le_2 {C : List (ℝ × ((ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)))} (hC : IsConvCombSep C) :
    (Istar.map (evalConvCombSep C)).sum ≤ 2 := by
  apply convCombSep_sum_le hC
  intro u₁ u₂ u₃ hu₁ hu₂ hu₃
  obtain ⟨h1a, h2a, h3a, h1_2a, h2_2a, h3_2a, p1, p2, p3, p4⟩ := sep_item_bounds hu₁ hu₂ hu₃
  unfold Istar
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  set a := u₁ (2/5); set b := u₂ (2/5); set c := u₃ (2/5)
  have hid : (2 : ℝ) - (a + b + c + 2 * ((1 - a) * (1 - b) * (1 - c))) =
      a * (1 - 2 * b) + b * (1 - 2 * c) + c * (1 - 2 * a) + 2 * a * b * c := by ring
  have hnn : 0 ≤ a * (1 - 2 * b) + b * (1 - 2 * c) + c * (1 - 2 * a) + 2 * a * b * c := by
    have t1 : 0 ≤ a * (1 - 2 * b) := mul_nonneg h1a (by linarith)
    have t2 : 0 ≤ b * (1 - 2 * c) := mul_nonneg h2a (by linarith)
    have t3 : 0 ≤ c * (1 - 2 * a) := mul_nonneg h3a (by linarith)
    have t4 : 0 ≤ 2 * a * b * c := by positivity
    linarith
  linarith

/-! ### Exact 14-Box Fractional Packing Bounding ALL Borel/Voxel Measures on `Istar` AND `Istar712` -/

/-- The 14-box fractional packing with general slab weight `α` (6 extreme slab positions)
and corner weight `β` (8 corner positions of `T`). -/
def fracPack14 (α β : ℝ) : List (ℝ × Placed) :=
  [ (α, ⟨boxL, 0, 0, 0⟩),     (α, ⟨boxL, 3/5, 0, 0⟩),
    (α, ⟨boxB, 0, 0, 0⟩),     (α, ⟨boxB, 0, 3/5, 0⟩),
    (α, ⟨boxN, 0, 0, 0⟩),     (α, ⟨boxN, 0, 0, 3/5⟩),
    (β, ⟨boxT, 0,   0,   0⟩), (β, ⟨boxT, 0,   0,   2/5⟩),
    (β, ⟨boxT, 0,   2/5, 0⟩), (β, ⟨boxT, 0,   2/5, 2/5⟩),
    (β, ⟨boxT, 2/5, 0,   0⟩), (β, ⟨boxT, 2/5, 0,   2/5⟩),
    (β, ⟨boxT, 2/5, 2/5, 0⟩), (β, ⟨boxT, 2/5, 2/5, 2/5⟩) ]

private lemma fracPack14_inBin {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∀ wp ∈ fracPack14 α β, 0 ≤ wp.1 ∧ wp.2.InBin := by
  intro wp hwp
  unfold fracPack14 at hwp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hwp
  rcases hwp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by assumption, by simp only [Placed.InBin, boxL, boxB, boxN, boxT]; norm_num⟩

private def indR (P : Prop) : ℝ := @ite ℝ P (Classical.propDecidable _) 1 0

private lemma ind_box_eq_mul (p : Placed) (pt : ℝ × ℝ × ℝ) (v : ℝ) :
    @ite ℝ (InOpenBox p pt) (Classical.propDecidable _) v 0 =
    v * (indR (p.x < pt.1 ∧ pt.1 < p.x + p.box.w) *
         indR (p.y < pt.2.1 ∧ pt.2.1 < p.y + p.box.h) *
         indR (p.z < pt.2.2 ∧ pt.2.2 < p.z + p.box.d)) := by
  unfold InOpenBox indR
  by_cases hx : p.x < pt.1 ∧ pt.1 < p.x + p.box.w <;>
  by_cases hy : p.y < pt.2.1 ∧ pt.2.1 < p.y + p.box.h <;>
  by_cases hz : p.z < pt.2.2 ∧ pt.2.2 < p.z + p.box.d
  · rw [@ite_true_of _ _ (Classical.propDecidable _) _ _ ⟨hx.1, hx.2, hy.1, hy.2, hz.1, hz.2⟩,
        @ite_true_of _ _ (Classical.propDecidable _) _ _ hx,
        @ite_true_of _ _ (Classical.propDecidable _) _ _ hy,
        @ite_true_of _ _ (Classical.propDecidable _) _ _ hz]
    ring
  all_goals
    have hnot : ¬ (p.x < pt.1 ∧ pt.1 < p.x + p.box.w ∧
        p.y < pt.2.1 ∧ pt.2.1 < p.y + p.box.h ∧
        p.z < pt.2.2 ∧ pt.2.2 < p.z + p.box.d) := fun h => by
      first
      | exact hx ⟨h.1, h.2.1⟩
      | exact hy ⟨h.2.2.1, h.2.2.2.1⟩
      | exact hz ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
    rw [@ite_false_of _ _ (Classical.propDecidable _) _ _ hnot]
    try rw [@ite_false_of _ _ (Classical.propDecidable _) _ _ hx]
    try rw [@ite_false_of _ _ (Classical.propDecidable _) _ _ hy]
    try rw [@ite_false_of _ _ (Classical.propDecidable _) _ _ hz]
    ring

private def slab1D (t : ℝ) : ℝ := indR (0 < t ∧ t < 2/5) + indR (3/5 < t ∧ t < 1)
private def corn1D (t : ℝ) : ℝ := indR (0 < t ∧ t < 3/5) + indR (2/5 < t ∧ t < 1)

private lemma slab_corn_1D (t : ℝ) :
    (0 ≤ slab1D t ∧ slab1D t ≤ 1 ∧ 0 ≤ corn1D t ∧ corn1D t ≤ 1) ∨
    (slab1D t = 0 ∧ corn1D t = 2) := by
  unfold slab1D corn1D indR
  by_cases hmid : 2/5 < t ∧ t < 3/5
  · right
    have n1 : ¬ (0 < t ∧ t < 2/5) := fun h => by linarith [hmid.1, h.2]
    have n2 : ¬ (3/5 < t ∧ t < 1) := fun h => by linarith [hmid.2, h.1]
    have y1 : 0 < t ∧ t < 3/5 := ⟨by linarith [hmid.1], hmid.2⟩
    have y2 : 2/5 < t ∧ t < 1 := ⟨hmid.1, by linarith [hmid.2]⟩
    rw [@ite_false_of _ _ (Classical.propDecidable _) _ _ n1,
        @ite_false_of _ _ (Classical.propDecidable _) _ _ n2,
        @ite_true_of _ _ (Classical.propDecidable _) _ _ y1,
        @ite_true_of _ _ (Classical.propDecidable _) _ _ y2]
    norm_num
  · left
    by_cases hle : t ≤ 2/5
    · have n2 : ¬ (3/5 < t ∧ t < 1) := fun h => by linarith [h.1]
      have nc2 : ¬ (2/5 < t ∧ t < 1) := fun h => by linarith [h.1]
      rw [@ite_false_of _ _ (Classical.propDecidable _) _ _ n2,
          @ite_false_of _ _ (Classical.propDecidable _) _ _ nc2]
      split_ifs <;> norm_num
    · have hge : 3/5 ≤ t := by
        by_contra hlt; exact hmid ⟨by linarith, by linarith⟩
      have n1 : ¬ (0 < t ∧ t < 2/5) := fun h => by linarith [h.2]
      have nc1 : ¬ (0 < t ∧ t < 3/5) := fun h => by linarith [h.2]
      rw [@ite_false_of _ _ (Classical.propDecidable _) _ _ n1,
          @ite_false_of _ _ (Classical.propDecidable _) _ _ nc1]
      split_ifs <;> norm_num

private lemma indR_le_one (P : Prop) : indR P ≤ 1 := by unfold indR; split_ifs <;> norm_num
private lemma indR_nonneg (P : Prop) : 0 ≤ indR P := by unfold indR; split_ifs <;> norm_num

private lemma slab_corn_3d_bound {α β sx sy sz cx cy cz : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hk0 : 3 * α + β ≤ 1) (hk3 : 8 * β ≤ 1)
    (hx : (0 ≤ sx ∧ sx ≤ 1 ∧ 0 ≤ cx ∧ cx ≤ 1) ∨ (sx = 0 ∧ cx = 2))
    (hy : (0 ≤ sy ∧ sy ≤ 1 ∧ 0 ≤ cy ∧ cy ≤ 1) ∨ (sy = 0 ∧ cy = 2))
    (hz : (0 ≤ sz ∧ sz ≤ 1 ∧ 0 ≤ cz ∧ cz ≤ 1) ∨ (sz = 0 ∧ cz = 2)) :
    α * (sx + sy + sz) + β * (cx * cy * cz) ≤ 1 := by
  rcases hx with ⟨_, hx_s, hx_c0, hx_c1⟩ | ⟨rfl, rfl⟩ <;>
  rcases hy with ⟨_, hy_s, hy_c0, hy_c1⟩ | ⟨rfl, rfl⟩ <;>
  rcases hz with ⟨_, hz_s, hz_c0, hz_c1⟩ | ⟨rfl, rfl⟩
  · have hc : cx * cy * cz ≤ 1 :=
      (mul_le_mul (mul_le_mul hx_c1 hy_c1 hy_c0 (by linarith)) hz_c1 hz_c0 (by norm_num)).trans (by norm_num)
    nlinarith
  · have hxy : cx * cy ≤ 1 := (mul_le_mul hx_c1 hy_c1 hy_c0 (by linarith)).trans (by norm_num)
    nlinarith
  · have hxz : cx * cz ≤ 1 := (mul_le_mul hx_c1 hz_c1 hz_c0 (by linarith)).trans (by norm_num)
    nlinarith
  · nlinarith
  · have hyz : cy * cz ≤ 1 := (mul_le_mul hy_c1 hz_c1 hz_c0 (by linarith)).trans (by norm_num)
    nlinarith
  · nlinarith
  · nlinarith
  · linarith

/-- Fast, exact pointwise coverage bound for `fracPack14 α β` via 1D factorization! -/
private lemma fracPack14_cov_le_one {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hk0 : 3 * α + β ≤ 1) (hk3 : 8 * β ≤ 1) :
    ∀ pt : ℝ × ℝ × ℝ,
      ((fracPack14 α β).map (fun wp =>
        @ite ℝ (InOpenBox wp.2 pt) (Classical.propDecidable _) wp.1 0)).sum ≤ 1 := by
  rintro ⟨x, y, z⟩
  unfold fracPack14
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  simp_rw [ind_box_eq_mul]
  dsimp only [boxL, boxB, boxN, boxT]
  norm_num only
  have hprod1 : ∀ P Q R : Prop, indR P * indR Q * indR R ≤ indR P := fun P Q R => by
    have h1 : indR Q * indR R ≤ 1 :=
      (mul_le_mul (indR_le_one Q) (indR_le_one R) (indR_nonneg R) (by norm_num)).trans (by norm_num)
    nlinarith [indR_nonneg P]
  have hprod2 : ∀ P Q R : Prop, indR P * indR Q * indR R ≤ indR Q := fun P Q R => by
    have h1 : indR P * indR R ≤ 1 :=
      (mul_le_mul (indR_le_one P) (indR_le_one R) (indR_nonneg R) (by norm_num)).trans (by norm_num)
    nlinarith [indR_nonneg Q]
  have hprod3 : ∀ P Q R : Prop, indR P * indR Q * indR R ≤ indR R := fun P Q R => by
    have h1 : indR P * indR Q ≤ 1 :=
      (mul_le_mul (indR_le_one P) (indR_le_one Q) (indR_nonneg Q) (by norm_num)).trans (by norm_num)
    nlinarith [indR_nonneg R]
  have s1 := mul_le_mul_of_nonneg_left (hprod1 (0 < x ∧ x < 2/5) (0 < y ∧ y < 9/10) (0 < z ∧ z < 9/10)) hα
  have s2 := mul_le_mul_of_nonneg_left (hprod1 (3/5 < x ∧ x < 1) (0 < y ∧ y < 9/10) (0 < z ∧ z < 9/10)) hα
  have s3 := mul_le_mul_of_nonneg_left (hprod2 (0 < x ∧ x < 9/10) (0 < y ∧ y < 2/5) (0 < z ∧ z < 9/10)) hα
  have s4 := mul_le_mul_of_nonneg_left (hprod2 (0 < x ∧ x < 9/10) (3/5 < y ∧ y < 1) (0 < z ∧ z < 9/10)) hα
  have s5 := mul_le_mul_of_nonneg_left (hprod3 (0 < x ∧ x < 9/10) (0 < y ∧ y < 9/10) (0 < z ∧ z < 2/5)) hα
  have s6 := mul_le_mul_of_nonneg_left (hprod3 (0 < x ∧ x < 9/10) (0 < y ∧ y < 9/10) (3/5 < z ∧ z < 1)) hα
  have hcorn :
      β * (indR (0 < x ∧ x < 3/5) * indR (0 < y ∧ y < 3/5) * indR (0 < z ∧ z < 3/5)) +
      (β * (indR (0 < x ∧ x < 3/5) * indR (0 < y ∧ y < 3/5) * indR (2/5 < z ∧ z < 1)) +
      (β * (indR (0 < x ∧ x < 3/5) * indR (2/5 < y ∧ y < 1) * indR (0 < z ∧ z < 3/5)) +
      (β * (indR (0 < x ∧ x < 3/5) * indR (2/5 < y ∧ y < 1) * indR (2/5 < z ∧ z < 1)) +
      (β * (indR (2/5 < x ∧ x < 1) * indR (0 < y ∧ y < 3/5) * indR (0 < z ∧ z < 3/5)) +
      (β * (indR (2/5 < x ∧ x < 1) * indR (0 < y ∧ y < 3/5) * indR (2/5 < z ∧ z < 1)) +
      (β * (indR (2/5 < x ∧ x < 1) * indR (2/5 < y ∧ y < 1) * indR (0 < z ∧ z < 3/5)) +
      β * (indR (2/5 < x ∧ x < 1) * indR (2/5 < y ∧ y < 1) * indR (2/5 < z ∧ z < 1)))))))) =
      β * (corn1D x * corn1D y * corn1D z) := by
    unfold corn1D; ring
  have htot := slab_corn_3d_bound hα hβ hk0 hk3
    (slab_corn_1D x) (slab_corn_1D y) (slab_corn_1D z)
  have hslab : α * (slab1D x + slab1D y + slab1D z) =
      α * indR (0 < x ∧ x < 2/5) + α * indR (3/5 < x ∧ x < 1) +
      α * indR (0 < y ∧ y < 2/5) + α * indR (3/5 < y ∧ y < 1) +
      α * indR (0 < z ∧ z < 2/5) + α * indR (3/5 < z ∧ z < 1) := by
    unfold slab1D; ring
  linarith

/-- General fractional-packing upper bound for ANY measure-induced 3D-DFF `F` (voxel OR Borel probability measure!). -/
lemma measure_induced_frac14_bound {F : Box → ℝ} {M : CubeMeasure} (hFM : IsMeasureInducedBy F M)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hk0 : 3 * α + β ≤ 1) (hk3 : 8 * β ≤ 1) :
    2 * α * (F boxL + F boxB + F boxN) + 8 * β * F boxT ≤ 1 := by
  have hM := M.hfrac (fracPack14 α β) (fracPack14_inBin hα hβ)
    (fracPack14_cov_le_one hα hβ hk0 hk3)
  have hF_le : ((fracPack14 α β).map (fun wp => wp.1 * F wp.2.box)).sum ≤
      ((fracPack14 α β).map (fun wp => wp.1 * M.measureBox wp.2)).sum := by
    apply sum_map_le_sum_map
    intro wp hwp
    have ⟨hw, hin⟩ := fracPack14_inBin hα hβ wp hwp
    exact mul_le_mul_of_nonneg_left (hFM.2 wp.2 hin) hw
  have heval : ((fracPack14 α β).map (fun wp => wp.1 * F wp.2.box)).sum =
      2 * α * (F boxL + F boxB + F boxN) + 8 * β * F boxT := by
    unfold fracPack14
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    ring
  linarith

/-- **Theorem (Tier 2 ⊊ Tier 3 on `Istar`):**
EVERY measure-induced 3D-DFF (every voxel measure on every grid `M ≥ 1` AND every Borel probability
measure on `ℝ³` with `μ(ℝ³) ≤ 1`) scores `≤ 2` on `Istar`, whereas `F*` scores `5/2` (`OPT = 3`)! -/
theorem Istar_measure_le_2 {F : Box → ℝ} {M : CubeMeasure} (hFM : IsMeasureInducedBy F M) :
    (Istar.map F).sum ≤ 2 := by
  have h := measure_induced_frac14_bound hFM (α := 1/4) (β := 1/8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold Istar
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  linarith

/-- Corollary specifically for any Mathlib Borel measure `μ` on `ℝ³` with `μ Set.univ ≤ 1`. -/
theorem Istar_borel_measure_le_2 {F : Box → ℝ} {μ : MeasureTheory.Measure (ℝ × ℝ × ℝ)}
    (hμ : μ Set.univ ≤ 1) (hFM : IsMeasureInducedBy F (CubeMeasure.ofBorelMeasure μ hμ)) :
    (Istar.map F).sum ≤ 2 :=
  Istar_measure_le_2 hFM

/-! ### Exact `11/8 = 1.375` (`+37.5%`) Strict Integrality Gap on 33-Item MPV Instance `Istar712` -/

lemma sum_map_replicate {α : Type*} (n : ℕ) (a : α) (f : α → ℝ) :
    ((List.replicate n a).map f).sum = (n : ℝ) * f a := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one, ih]
    ring

theorem Istar712_Fstar_eq : (Istar712.map Fstar).sum = 33/2 := by
  unfold Istar712
  simp only [List.map_append, List.sum_append, sum_map_replicate,
    Fstar_boxL, Fstar_boxB, Fstar_boxN, Fstar_boxT]
  norm_num

theorem Istar712_rotatable_bins_ge_17 {bins : List (List Placed)}
    (hP : RotatableBinPacking Istar712 bins) : 17 ≤ bins.length := by
  have hlb := valid3DDFF_rotatable_bin_lb Fstar_valid Fstar_S3Sym hP
  rw [Istar712_Fstar_eq] at hlb
  have : (16 : ℝ) < (bins.length : ℝ) := by linarith
  have hlt : 16 < bins.length := by exact_mod_cast this
  omega

/-- Every measure-induced 3D-DFF (voxel OR Borel probability measure!) scores `≤ 12` on `Istar712`,
yielding an exact `11/8 = 1.375` (`+37.5%`) strict gap vs `F* = 33/2`! -/
theorem Istar712_measure_le_12 {F : Box → ℝ} {M : CubeMeasure} (hFM : IsMeasureInducedBy F M) :
    (Istar712.map F).sum ≤ 12 := by
  have h := measure_induced_frac14_bound hFM (α := 7/24) (β := 1/8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold Istar712
  simp only [List.map_append, List.sum_append, sum_map_replicate]
  push_cast
  linarith

/-- Corollary for any Mathlib Borel measure `μ` on `ℝ³` with `μ Set.univ ≤ 1` on `Istar712`. -/
theorem Istar712_borel_measure_le_12 {F : Box → ℝ} {μ : MeasureTheory.Measure (ℝ × ℝ × ℝ)}
    (hμ : μ Set.univ ≤ 1) (hFM : IsMeasureInducedBy F (CubeMeasure.ofBorelMeasure μ hμ)) :
    (Istar712.map F).sum ≤ 12 :=
  Istar712_measure_le_12 hFM

/-- Every finite convex combination of continuous separable 1D-product DFFs ALSO scores `≤ 12` on `Istar712`! -/
theorem Istar712_sep_le_12 {C : List (ℝ × ((ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)))} (hC : IsConvCombSep C) :
    (Istar712.map (evalConvCombSep C)).sum ≤ 12 := by
  apply convCombSep_sum_le hC
  intro u₁ u₂ u₃ hu₁ hu₂ hu₃
  obtain ⟨h1a, h2a, h3a, h1_2a, h2_2a, h3_2a, p1, p2, p3, p4⟩ := sep_item_bounds hu₁ hu₂ hu₃
  unfold Istar712
  simp only [List.map_append, List.sum_append, sum_map_replicate]
  push_cast
  set a := u₁ (2/5); set b := u₂ (2/5); set c := u₃ (2/5)
  have hid : (12 : ℝ) - (7 * (a + b + c) + 12 * ((1 - a) * (1 - b) * (1 - c))) =
      5 * (a * (1 - 2 * b) * (1 - 2 * c) + b * (1 - 2 * c) * (1 - 2 * a) + c * (1 - 2 * a) * (1 - 2 * b)) +
      8 * (a * b * (1 - 2 * c) + b * c * (1 - 2 * a) + c * a * (1 - 2 * b)) := by ring
  have hrx : 0 ≤ 1 - 2 * a := by linarith
  have hry : 0 ≤ 1 - 2 * b := by linarith
  have hrz : 0 ≤ 1 - 2 * c := by linarith
  have hnn : 0 ≤ 5 * (a * (1 - 2 * b) * (1 - 2 * c) + b * (1 - 2 * c) * (1 - 2 * a) +
      c * (1 - 2 * a) * (1 - 2 * b)) +
      8 * (a * b * (1 - 2 * c) + b * c * (1 - 2 * a) + c * a * (1 - 2 * b)) := by positivity
  linarith

/-- Explicit optimal 17-bin packing of `Istar712`:
7 bins `{L, T}`, 5 bins `{B, T}`, 1 bin `{B, B}`, 3 bins `{N, N}`, 1 bin `{N}` (total = 17 bins!). -/
def Istar712_opt_bins : List (List Placed) :=
  List.replicate 7 [⟨boxL, 0, 0, 0⟩, ⟨boxT, 2/5, 0, 0⟩] ++
  List.replicate 5 [⟨boxB, 0, 0, 0⟩, ⟨boxT, 0, 2/5, 0⟩] ++
  [[⟨boxB, 0, 0, 0⟩, ⟨boxB, 0, 2/5, 0⟩]] ++
  List.replicate 3 [⟨boxN, 0, 0, 0⟩, ⟨boxN, 0, 0, 2/5⟩] ++
  [[⟨boxN, 0, 0, 0⟩]]

private lemma flatMap_replicate_pair (n : ℕ) (a b : Box) :
    ((List.replicate n [a, b]).flatten).Perm (List.replicate n a ++ List.replicate n b) := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append]
    apply List.Perm.cons
    exact (List.Perm.cons b ih).trans List.perm_middle.symm

theorem Istar712_opt_valid : FixedBinPacking Istar712 Istar712_opt_bins ∧ Istar712_opt_bins.length = 17 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro B hB
    unfold Istar712_opt_bins at hB
    simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hB
    rcases hB with ((((⟨_, rfl⟩ | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩) | rfl)
    · exact valid_bin_LT
    · exact valid_bin_BT
    · exact valid_bin_BB
    · exact valid_bin_NN
    · exact valid_bin_N
  · have hflat_LT : ((List.replicate 7 [⟨boxL, 0, 0, 0⟩, ⟨boxT, 2/5, 0, 0⟩]).flatMap (List.map Placed.box)).Perm
        (List.replicate 7 boxL ++ List.replicate 7 boxT) := by
      simpa only [List.flatMap, List.map_replicate, List.map_cons, List.map_nil] using flatMap_replicate_pair 7 boxL boxT
    have hflat_BT : ((List.replicate 5 [⟨boxB, 0, 0, 0⟩, ⟨boxT, 0, 2/5, 0⟩]).flatMap (List.map Placed.box)).Perm
        (List.replicate 5 boxB ++ List.replicate 5 boxT) := by
      simpa only [List.flatMap, List.map_replicate, List.map_cons, List.map_nil] using flatMap_replicate_pair 5 boxB boxT
    have hflat_NN : ((List.replicate 3 [⟨boxN, 0, 0, 0⟩, ⟨boxN, 0, 0, 2/5⟩]).flatMap (List.map Placed.box)).Perm
        (List.replicate 3 boxN ++ List.replicate 3 boxN) := by
      simpa only [List.flatMap, List.map_replicate, List.map_cons, List.map_nil] using flatMap_replicate_pair 3 boxN boxN
    unfold Istar712_opt_bins Istar712
    simp only [List.flatMap_append]
    have hflat_BB : ([[⟨boxB, 0, 0, 0⟩, ⟨boxB, 0, 2/5, 0⟩]].flatMap (List.map Placed.box)) = [boxB, boxB] := rfl
    have hflat_N1 : ([[⟨boxN, 0, 0, 0⟩]].flatMap (List.map Placed.box)) = [boxN] := rfl
    rw [hflat_BB, hflat_N1]
    have h1 := ((((hflat_LT.append hflat_BT).append (List.Perm.refl [boxB, boxB])).append hflat_NN).append (List.Perm.refl [boxN]))
    have hB7 : List.replicate 5 boxB ++ [boxB, boxB] = List.replicate 7 boxB := rfl
    have hN7 : (List.replicate 3 boxN ++ List.replicate 3 boxN) ++ [boxN] = List.replicate 7 boxN := rfl
    have hT12 : List.replicate 7 boxT ++ List.replicate 5 boxT = List.replicate 12 boxT := rfl
    refine h1.trans ?_
    have h2 : (((List.replicate 7 boxL ++ List.replicate 7 boxT) ++
          (List.replicate 5 boxB ++ List.replicate 5 boxT)) ++ [boxB, boxB] ++
          (List.replicate 3 boxN ++ List.replicate 3 boxN) ++ [boxN]).Perm
        (List.replicate 7 boxL ++ (List.replicate 7 boxT ++ List.replicate 5 boxT) ++
          (List.replicate 5 boxB ++ [boxB, boxB]) ++
          ((List.replicate 3 boxN ++ List.replicate 3 boxN) ++ [boxN])) := by
      simp only [List.append_assoc]
      apply List.Perm.append_left
      apply List.Perm.append_left
      rw [← List.append_assoc (List.replicate 5 boxB), ← List.append_assoc (List.replicate 5 boxT)]
      exact List.Perm.append_right _ List.perm_append_comm
    refine h2.trans ?_
    rw [hT12, hB7, hN7]
    simp only [List.append_assoc]
    apply List.Perm.append_left
    have h3 : (List.replicate 12 boxT ++ (List.replicate 7 boxB ++ List.replicate 7 boxN)).Perm
        ((List.replicate 7 boxB ++ List.replicate 7 boxN) ++ List.replicate 12 boxT) :=
      List.perm_append_comm
    simpa only [List.append_assoc] using h3
  · unfold Istar712_opt_bins
    simp

end NonSep3DDFF
