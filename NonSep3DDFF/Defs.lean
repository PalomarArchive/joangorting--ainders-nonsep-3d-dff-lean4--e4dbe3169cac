/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under Apache-2.0 license.
-/
module

public import NonSep3DDFF.Spec
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Core Lemmas and Measure Bridges for 3D Orthogonal Bin Packing and Dual Feasible Functions

Builds on `NonSep3DDFF.Spec` with bin-count lower-bound lemmas, discrete point measures,
Borel probability measure bridge (`CubeMeasure.ofBorelMeasure`), and convex-combination bounds.
-/

@[expose] public section

namespace NonSep3DDFF

lemma openBox_disjoint_of_sep {p q : Placed} (h : Sep p q) (pt : ℝ × ℝ × ℝ) :
    ¬(InOpenBox p pt ∧ InOpenBox q pt) := by
  rintro ⟨hp, hq⟩
  rcases h with h | h | h | h | h | h <;> linarith [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2,
    hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2]

structure PointMeasure where
  pts : List (ℝ × (ℝ × ℝ × ℝ))
  hnonneg : ∀ pw ∈ pts, 0 ≤ pw.1
  hsum : (pts.map Prod.fst).sum ≤ 1

/-- Measure of a placed box under a finite `PointMeasure`. -/
noncomputable def PointMeasure.evalBox (μ : PointMeasure) (p : Placed) : ℝ :=
  (μ.pts.map (fun pw => @ite ℝ (InOpenBox p pw.2) (Classical.propDecidable _) pw.1 0)).sum

/-! ### Fundamental Lemmas for List Sums, Bin Lower Bounds, and Measure Constructions -/

lemma sum_map_le_sum_map {α : Type*} (L : List α) (f g : α → ℝ) (h : ∀ x ∈ L, f x ≤ g x) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    linarith

lemma sum_map_eq_of_forall {α : Type*} (L : List α) (f g : α → ℝ) (h : ∀ x ∈ L, f x = g x) :
    (L.map f).sum = (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

lemma sum_map_perm {α : Type*} {L₁ L₂ : List α} (h : L₁.Perm L₂) (f : α → ℝ) :
    (L₁.map f).sum = (L₂.map f).sum :=
  (h.map f).sum_eq

lemma sum_map_flatMap {α β : Type*} (L : List α) (g : α → List β) (f : β → ℝ) :
    ((L.flatMap g).map f).sum = (L.map (fun a => ((g a).map f).sum)).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

lemma sum_map_const_le {α : Type*} (L : List α) (f : α → ℝ) (c : ℝ) (h : ∀ x ∈ L, f x ≤ c) :
    (L.map f).sum ≤ (L.length : ℝ) * c := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    linarith

/-- Any valid 3D-DFF gives a valid lower bound on the number of bins in any fixed-orientation packing. -/
theorem valid3DDFF_fixed_bin_lb {F : Box → ℝ} (hF : Valid3DDFF F)
    {I : List Box} {bins : List (List Placed)} (hP : FixedBinPacking I bins) :
    (I.map F).sum ≤ (bins.length : ℝ) := by
  rw [← sum_map_perm hP.2 F, sum_map_flatMap]
  have h1 : (bins.map (fun B => ((B.map Placed.box).map F).sum)).sum ≤ (bins.length : ℝ) * 1 := by
    apply sum_map_const_le
    intro B hB
    rw [List.map_map]
    exact hF.2 B (hP.1 B hB)
  linarith

lemma sum_map_eq_of_forall₂ {F : Box → ℝ} (hS : IsS3Sym F) {I' I : List Box}
    (hrot : List.Forall₂ IsRotationOf I' I) : (I'.map F).sum = (I.map F).sum := by
  induction hrot with
  | nil => rfl
  | cons hr _ ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [hS _ _ hr, ih]

/-- Any `S₃`-symmetric valid 3D-DFF gives a valid lower bound on the number of bins
in any 90°-rotatable 3D bin packing. -/
theorem valid3DDFF_rotatable_bin_lb {F : Box → ℝ} (hF : Valid3DDFF F) (hS : IsS3Sym F)
    {I : List Box} {bins : List (List Placed)} (hP : RotatableBinPacking I bins) :
    (I.map F).sum ≤ (bins.length : ℝ) := by
  rcases hP.2 with ⟨I', hperm, hrot⟩
  rw [← sum_map_eq_of_forall₂ hS hrot, ← sum_map_perm hperm F, sum_map_flatMap]
  have h1 : (bins.map (fun B => ((B.map Placed.box).map F).sum)).sum ≤ (bins.length : ℝ) * 1 := by
    apply sum_map_const_le
    intro B hB
    rw [List.map_map]
    exact hF.2 B (hP.1 B hB)
  linarith

/-- Swapping two finite list sums over `ℝ`. -/
lemma sum_map_sum_swap {α β : Type*} (A : List α) (B : List β) (g : α → β → ℝ) :
    (A.map (fun a => (B.map (fun b => g a b)).sum)).sum =
    (B.map (fun b => (A.map (fun a => g a b)).sum)).sum := by
  induction A with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    symm
    induction B with
    | nil => simp
    | cons _ _ _ => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction B with
    | nil => simp
    | cons b s ihb =>
      simp only [List.map_cons, List.sum_cons]
      linarith

lemma sum_map_mul_left {α : Type*} (L : List α) (c : ℝ) (f : α → ℝ) :
    (L.map (fun a => c * f a)).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

lemma sum_map_mul_right {α : Type*} (L : List α) (c : ℝ) (f : α → ℝ) :
    (L.map (fun a => f a * c)).sum = (L.map f).sum * c := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

lemma sum_map_nonneg {α : Type*} (L : List α) (f : α → ℝ) (h : ∀ a ∈ L, 0 ≤ f a) :
    0 ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    linarith

/-- Any finite `PointMeasure` defines a `CubeMeasure`. -/
noncomputable def CubeMeasure.ofPointMeasure (μ : PointMeasure) : CubeMeasure where
  measureBox := μ.evalBox
  hnonneg := by
    intro p
    unfold PointMeasure.evalBox
    apply sum_map_nonneg
    intro pw hpw
    split_ifs
    · exact μ.hnonneg pw hpw
    · linarith
  hfrac := by
    intro FP hFP hcov
    have h1 : (FP.map (fun wp => wp.1 * μ.evalBox wp.2)).sum =
        (μ.pts.map (fun pw => pw.1 * (FP.map (fun wp =>
          @ite ℝ (InOpenBox wp.2 pw.2) (Classical.propDecidable _) wp.1 0)).sum)).sum := by
      unfold PointMeasure.evalBox
      have hrew : (FP.map (fun wp => wp.1 *
          (μ.pts.map (fun pw => @ite ℝ (InOpenBox wp.2 pw.2) (Classical.propDecidable _) pw.1 0)).sum)).sum =
          (FP.map (fun wp => (μ.pts.map (fun pw =>
            wp.1 * @ite ℝ (InOpenBox wp.2 pw.2) (Classical.propDecidable _) pw.1 0)).sum)).sum := by
        apply sum_map_eq_of_forall
        intro wp _
        rw [sum_map_mul_left]
      rw [hrew, sum_map_sum_swap]
      apply sum_map_eq_of_forall
      intro pw _
      rw [← sum_map_mul_left]
      apply sum_map_eq_of_forall
      intro wp _
      split_ifs <;> ring
    rw [h1]
    have h2 : (μ.pts.map (fun pw => pw.1 * (FP.map (fun wp =>
        @ite ℝ (InOpenBox wp.2 pw.2) (Classical.propDecidable _) wp.1 0)).sum)).sum ≤
        (μ.pts.map Prod.fst).sum := by
      apply sum_map_le_sum_map
      intro pw hpw
      have hnn := μ.hnonneg pw hpw
      have hc := hcov pw.2
      nlinarith
    linarith [μ.hsum]

/-- Any Borel measure on `ℝ³` with `μ(ℝ³) ≤ 1` defines a `CubeMeasure` via `p ↦ (μ (OpenBoxSet p)).toReal`. -/
noncomputable def CubeMeasure.ofBorelMeasure
    (μ : MeasureTheory.Measure (ℝ × ℝ × ℝ)) (hμ : μ Set.univ ≤ 1) : CubeMeasure where
  measureBox := fun p => (μ (OpenBoxSet p)).toReal
  hnonneg := fun _ => ENNReal.toReal_nonneg
  hfrac := by
    intro FP hFP hcov
    have hfin : ∀ p : Placed, μ (OpenBoxSet p) ≠ ⊤ := fun p =>
      ne_top_of_le_ne_top ENNReal.one_ne_top ((MeasureTheory.measure_mono (Set.subset_univ _)).trans hμ)
    have hstep : ∀ L : List (ℝ × Placed),
        (∀ wp ∈ L, 0 ≤ wp.1) →
        (L.map (fun wp => wp.1 * (μ (OpenBoxSet wp.2)).toReal)).sum =
        (∫⁻ pt, (L.map (fun wp =>
          @ite ENNReal (InOpenBox wp.2 pt) (Classical.propDecidable _) (ENNReal.ofReal wp.1) 0)).sum ∂μ).toReal := by
      intro L hL
      induction L with
      | nil => simp
      | cons wp t ih =>
        have hwp0 : 0 ≤ wp.1 := hL wp (by simp)
        have ht0 : ∀ x ∈ t, 0 ≤ x.1 := fun x hx => hL x (by simp [hx])
        simp only [List.map_cons, List.sum_cons]
        have hmeas_box : MeasurableSet (OpenBoxSet wp.2) := by
          have heq : OpenBoxSet wp.2 =
              (Set.Ioo wp.2.x (wp.2.x + wp.2.box.w)) ×ˢ
              ((Set.Ioo wp.2.y (wp.2.y + wp.2.box.h)) ×ˢ
               (Set.Ioo wp.2.z (wp.2.z + wp.2.box.d))) := by
            ext ⟨a, b, c⟩
            simp [OpenBoxSet, InOpenBox, Set.mem_prod, Set.mem_Ioo, and_assoc]
          rw [heq]
          exact measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)
        have hind_eq : (fun pt => @ite ENNReal (InOpenBox wp.2 pt) (Classical.propDecidable _) (ENNReal.ofReal wp.1) 0) =
            Set.indicator (OpenBoxSet wp.2) (fun _ => ENNReal.ofReal wp.1) := by
          ext pt
          by_cases h : InOpenBox wp.2 pt
          · simp [Set.indicator, OpenBoxSet, h]
          · simp [Set.indicator, OpenBoxSet, h]
        have hhead_meas : Measurable (fun pt =>
            @ite ENNReal (InOpenBox wp.2 pt) (Classical.propDecidable _) (ENNReal.ofReal wp.1) 0) := by
          rw [hind_eq]
          exact measurable_const.indicator hmeas_box
        have hhead_int : ∫⁻ pt, (@ite ENNReal (InOpenBox wp.2 pt) (Classical.propDecidable _) (ENNReal.ofReal wp.1) 0) ∂μ =
            ENNReal.ofReal wp.1 * μ (OpenBoxSet wp.2) := by
          rw [hind_eq, MeasureTheory.lintegral_indicator hmeas_box, MeasureTheory.lintegral_const,
            MeasureTheory.Measure.restrict_apply_univ]
        have htail_fin : ∫⁻ pt, (t.map (fun x =>
            @ite ENNReal (InOpenBox x.2 pt) (Classical.propDecidable _) (ENNReal.ofReal x.1) 0)).sum ∂μ ≠ ⊤ := by
          have hle : ∀ pt, (t.map (fun x =>
              @ite ENNReal (InOpenBox x.2 pt) (Classical.propDecidable _) (ENNReal.ofReal x.1) 0)).sum ≤
              (t.map (fun x => ENNReal.ofReal x.1)).sum := by
            intro pt
            clear ih hL hwp0 ht0 hhead_meas hhead_int hmeas_box hind_eq
            induction t with
            | nil => simp
            | cons y s ihs =>
              simp only [List.map_cons, List.sum_cons]
              apply add_le_add _ ihs
              split_ifs <;> simp
          have h1 : ∫⁻ pt, (t.map (fun x =>
              @ite ENNReal (InOpenBox x.2 pt) (Classical.propDecidable _) (ENNReal.ofReal x.1) 0)).sum ∂μ ≤
              ∫⁻ _pt, (t.map (fun x => ENNReal.ofReal x.1)).sum ∂μ :=
            MeasureTheory.lintegral_mono hle
          rw [MeasureTheory.lintegral_const] at h1
          have hsum_ne : (t.map (fun x => ENNReal.ofReal x.1)).sum ≠ ⊤ := by
            clear ih hL hwp0 ht0 hhead_meas hhead_int hmeas_box hind_eq hle h1
            induction t with
            | nil => simp
            | cons y s ihs =>
              simp only [List.map_cons, List.sum_cons]
              exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ihs⟩
          exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hsum_ne (ne_top_of_le_ne_top ENNReal.one_ne_top hμ)) h1
        rw [MeasureTheory.lintegral_add_left hhead_meas, hhead_int,
          ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin wp.2)) htail_fin,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal hwp0, ih ht0]
    rw [hstep FP (fun wp hwp => (hFP wp hwp).1)]
    have hpt_le : ∀ pt : ℝ × ℝ × ℝ,
        (FP.map (fun wp => @ite ENNReal (InOpenBox wp.2 pt) (Classical.propDecidable _) (ENNReal.ofReal wp.1) 0)).sum ≤ 1 := by
      intro pt
      have heq : (FP.map (fun wp => @ite ENNReal (InOpenBox wp.2 pt) (Classical.propDecidable _) (ENNReal.ofReal wp.1) 0)).sum =
          ENNReal.ofReal ((FP.map (fun wp => @ite ℝ (InOpenBox wp.2 pt) (Classical.propDecidable _) wp.1 0)).sum) := by
        have hnn : ∀ wp ∈ FP, 0 ≤ @ite ℝ (InOpenBox wp.2 pt) (Classical.propDecidable _) wp.1 0 := by
          intro wp hwp; split_ifs; exact (hFP wp hwp).1; linarith
        clear hcov hstep hfin
        induction FP with
        | nil => simp
        | cons wp t ih =>
          have h1 := hnn wp (by simp)
          have h2 : 0 ≤ (t.map (fun x => @ite ℝ (InOpenBox x.2 pt) (Classical.propDecidable _) x.1 0)).sum :=
            sum_map_nonneg t _ (fun x hx => hnn x (by simp [hx]))
          simp only [List.map_cons, List.sum_cons]
          rw [ENNReal.ofReal_add h1 h2, ← ih (fun x hx => hFP x (by simp [hx])) (fun x hx => hnn x (by simp [hx]))]
          congr 1
          split_ifs <;> simp
      rw [heq]
      exact ENNReal.ofReal_le_one.mpr (hcov pt)
    have hint_le : ∫⁻ pt, (FP.map (fun wp =>
        @ite ENNReal (InOpenBox wp.2 pt) (Classical.propDecidable _) (ENNReal.ofReal wp.1) 0)).sum ∂μ ≤ 1 := by
      calc ∫⁻ pt, _ ∂μ ≤ ∫⁻ _pt, (1 : ENNReal) ∂μ := MeasureTheory.lintegral_mono hpt_le
        _ = 1 * μ Set.univ := MeasureTheory.lintegral_const 1
        _ = μ Set.univ := one_mul _
        _ ≤ 1 := hμ
    calc (∫⁻ pt, _ ∂μ).toReal ≤ (1 : ENNReal).toReal :=
          ENNReal.toReal_mono ENNReal.one_ne_top hint_le
      _ = 1 := by simp

/-- Any `IsMeasureInducedBy F M` is a valid 3D-DFF! -/
theorem valid3DDFF_of_measureInduced {F : Box → ℝ} {M : CubeMeasure}
    (hFM : IsMeasureInducedBy F M) : Valid3DDFF F := by
  refine ⟨hFM.1, ?_⟩
  intro P hP
  have h1 : (P.map (fun p => F p.box)).sum ≤ (P.map (fun p => M.measureBox p)).sum :=
    sum_map_le_sum_map P _ _ (fun p hp => hFM.2 p (hP.1 p hp))
  have h2 : (P.map (fun p => M.measureBox p)).sum =
      ((P.map (fun p => ((1 : ℝ), p))).map (fun wp => wp.1 * M.measureBox wp.2)).sum := by
    rw [List.map_map]
    apply sum_map_eq_of_forall
    intro p _; simp
  rw [h2] at h1
  have h3 : ((P.map (fun p => ((1 : ℝ), p))).map (fun wp => wp.1 * M.measureBox wp.2)).sum ≤ 1 := by
    apply M.hfrac (P.map (fun p => ((1 : ℝ), p)))
    · intro wp hwp
      rcases List.mem_map.mp hwp with ⟨p, hp, rfl⟩
      exact ⟨by norm_num, hP.1 p hp⟩
    · intro pt
      have hrew : ((P.map (fun p => ((1 : ℝ), p))).map
          (fun wp => @ite ℝ (InOpenBox wp.2 pt) (Classical.propDecidable _) wp.1 0)).sum =
          (P.map (fun x => @ite ℝ (InOpenBox x pt) (Classical.propDecidable _) 1 0)).sum := by
        rw [List.map_map]
        apply sum_map_eq_of_forall
        intro x _; rfl
      rw [hrew]
      have hpw := hP.2
      clear h1 h2 hFM hrew
      induction P with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons]
        have ⟨ha_sep, ht_pw⟩ := List.pairwise_cons.mp hpw
        split_ifs with h_in
        · have hzero : (t.map (fun x => @ite ℝ (InOpenBox x pt) (Classical.propDecidable _) 1 0)).sum = 0 := by
            have h0 : ∀ x ∈ t, @ite ℝ (InOpenBox x pt) (Classical.propDecidable _) 1 0 = 0 := by
              intro x hx
              have hnot : ¬ InOpenBox x pt := fun hxin =>
                openBox_disjoint_of_sep (ha_sep x hx) pt ⟨h_in, hxin⟩
              simp [hnot]
            rw [sum_map_eq_of_forall t _ (fun _ => 0) h0]
            simp
          linarith
        · have ht_le := ih ⟨fun p hp => hP.1 p (by simp [hp]), ht_pw⟩ ht_pw
          linarith
  linarith

/-- Any finite convex combination of valid upper bounds transfers from single products to convex combinations. -/
lemma convCombSep_sum_le {I : List Box} {U : ℝ}
    {C : List (ℝ × ((ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)))} (hC : IsConvCombSep C)
    (hsingle : ∀ u₁ u₂ u₃ : ℝ → ℝ, IsDFF1D u₁ → IsDFF1D u₂ → IsDFF1D u₃ →
      (I.map (prodDFF (u₁, u₂, u₃))).sum ≤ U) :
    (I.map (evalConvCombSep C)).sum ≤ U := by
  unfold evalConvCombSep
  rw [sum_map_sum_swap]
  have h1 : (C.map (fun c => (I.map (fun b => c.1 * prodDFF c.2 b)).sum)).sum ≤
      (C.map (fun c => c.1 * U)).sum := by
    apply sum_map_le_sum_map
    intro c hc
    rw [sum_map_mul_left]
    have ⟨hc0, hu1, hu2, hu3⟩ := hC.1 c hc
    have hs := hsingle c.2.1 c.2.2.1 c.2.2.2 hu1 hu2 hu3
    nlinarith
  rw [sum_map_mul_right, hC.2] at h1
  linarith


lemma ite_true_of {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by
  split_ifs; rfl

lemma ite_false_of {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  split_ifs; rfl

end NonSep3DDFF
