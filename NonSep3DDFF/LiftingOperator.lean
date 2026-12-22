/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under Apache-2.0 license.
-/
module

public import NonSep3DDFF.Defs

/-!
# General Non-Voxel 3D-DFF Lifting Operator `Φ` and Canonical DFF `F*`

Constructs the general asymmetric 3D-DFF lifting operator
`PhiGuarded s₁ s₂ s₃ u₁ u₂ u₃ : Box → ℝ` lifting ANY three 1D DFFs `u₁, u₂, u₃` (with ZERO
monotonicity requirement) and ANY thresholds `s₁, s₂, s₃ ∈ (0, 1/2]` into a certified
3D-DFF (not Tier-2-induced in general).

When `s₁ = s₂ = s₃` and `u₁ = u₂ = u₃`, `PhiGuarded` is `S₃`-symmetric, hence valid simultaneously
for fixed-orientation and full 90°-rotatable 3D bin packing.

Specializing `s = 1/3` and `u(x) = (1/2) · 1_{x > 1/3}` yields `F*`, which strictly separates from
all separable 1D-product DFFs and all continuous Borel/voxel-measure 3D-DFFs.
-/

@[expose] public section

namespace NonSep3DDFF

/-- Every nonempty list of pairs `(x, w)` has a split `L₁ ++ m :: L₂` where `m.1` is minimal. -/
lemma list_exists_min_fst : ∀ (L : List (ℝ × ℝ)), L ≠ [] →
    ∃ (L₁ L₂ : List (ℝ × ℝ)) (m : ℝ × ℝ),
      L = L₁ ++ m :: L₂ ∧ ∀ q ∈ L₁ ++ L₂, m.1 ≤ q.1
  | [], h => absurd rfl h
  | [a], _ => ⟨[], [], a, rfl, by simp⟩
  | a :: b :: t, _ => by
    obtain ⟨L₁, L₂, m, heq, hmin⟩ := list_exists_min_fst (b :: t) (List.cons_ne_nil _ _)
    by_cases hle : a.1 ≤ m.1
    · refine ⟨[], b :: t, a, rfl, ?_⟩
      intro q hq
      simp only [List.nil_append] at hq
      rw [heq] at hq
      rcases List.mem_append.mp hq with h1 | h2
      · exact hle.trans (hmin q (List.mem_append.mpr (Or.inl h1)))
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · exact hle
        · exact hle.trans (hmin q (List.mem_append.mpr (Or.inr h2')))
    · push Not at hle
      refine ⟨a :: L₁, L₂, m, by simp [heq], ?_⟩
      intro q hq
      simp only [List.cons_append, List.mem_cons] at hq
      rcases hq with rfl | hq'
      · exact le_of_lt hle
      · exact hmin q hq'

/-- Removing an element from a pairwise list preserves pairwise relation and yields cross-relations. -/
lemma pairwise_remove_mid {α : Type*} {R : α → α → Prop} {L₁ L₂ : List α} {m : α}
    (h : (L₁ ++ m :: L₂).Pairwise R) :
    (L₁ ++ L₂).Pairwise R ∧
    (∀ a ∈ L₁, R a m) ∧ (∀ b ∈ L₂, R m b) := by
  rw [List.pairwise_append] at h
  rcases h with ⟨hL1, hmL2, hcross⟩
  rw [List.pairwise_cons] at hmL2
  rcases hmL2 with ⟨hm_L2, hL2⟩
  refine ⟨?_, ?_, hm_L2⟩
  · rw [List.pairwise_append]
    exact ⟨hL1, hL2, fun a ha b hb => hcross a ha b (by simp [hb])⟩
  · intro a ha
    exact hcross a ha m (by simp)

/-- Enrich a `Pairwise R` proof with list membership on both arguments. -/
private lemma pairwise_with_mem {α : Type*} {R : α → α → Prop} {L S : List α}
    (hmem : ∀ x ∈ L, x ∈ S) (h : L.Pairwise R) :
    L.Pairwise (fun a b => a ∈ S ∧ b ∈ S ∧ R a b) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at h ⊢
    exact ⟨fun b hb => ⟨hmem a (by simp), hmem b (by simp [hb]), h.1 b hb⟩,
      ih (fun x hx => hmem x (by simp [hx])) h.2⟩

/-- 1D interval separation sum lemma: pairwise separated intervals in `[a, b]` have total length `≤ b - a`. -/
lemma sep1d_sum_le (a b : ℝ) (hab : a ≤ b) (L : List (ℝ × ℝ))
    (hin : ∀ iv ∈ L, a ≤ iv.1 ∧ 0 < iv.2 ∧ iv.1 + iv.2 ≤ b)
    (hpw : L.Pairwise (fun p q => p.1 + p.2 ≤ q.1 ∨ q.1 + q.2 ≤ p.1)) :
    (L.map Prod.snd).sum ≤ b - a := by
  generalize hn : L.length = n
  induction n generalizing a L with
  | zero =>
    cases L with
    | nil => simp; linarith
    | cons _ _ => simp at hn
  | succ k ih =>
    have hne : L ≠ [] := by intro h; subst h; simp at hn
    obtain ⟨L₁, L₂, m, rfl, hmin⟩ := list_exists_min_fst L hne
    have ⟨hpw', hL1m, hmL2⟩ := pairwise_remove_mid hpw
    have hm_in : a ≤ m.1 ∧ 0 < m.2 ∧ m.1 + m.2 ≤ b := hin m (by simp)
    have hlen : (L₁ ++ L₂).length = k := by
      simp only [List.length_append, List.length_cons] at hn ⊢
      omega
    have hin' : ∀ iv ∈ L₁ ++ L₂, m.1 + m.2 ≤ iv.1 ∧ 0 < iv.2 ∧ iv.1 + iv.2 ≤ b := by
      intro iv hiv
      have hiv_in : a ≤ iv.1 ∧ 0 < iv.2 ∧ iv.1 + iv.2 ≤ b := by
        apply hin
        rcases List.mem_append.mp hiv with h1 | h2
        · exact List.mem_append.mpr (Or.inl h1)
        · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h2))
      have hsep : m.1 + m.2 ≤ iv.1 ∨ iv.1 + iv.2 ≤ m.1 := by
        rcases List.mem_append.mp hiv with h1 | h2
        · exact (hL1m iv h1).symm
        · exact hmL2 iv h2
      have hle : m.1 ≤ iv.1 := hmin iv hiv
      refine ⟨?_, hiv_in.2.1, hiv_in.2.2⟩
      rcases hsep with h | h
      · exact h
      · linarith [hiv_in.2.1]
    have hrest := ih (m.1 + m.2) hm_in.2.2 (L₁ ++ L₂) hin' hpw' hlen
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at hrest ⊢
    linarith [hm_in.1]

private def IsFull (s₁ s₂ s₃ : ℝ) (b : Box) : Prop :=
  1 - s₁ < b.w ∧ 1 - s₂ < b.h ∧ 1 - s₃ < b.d

private def IsFat (b : Box) : Prop :=
  1/2 < b.w ∧ 1/2 < b.h ∧ 1/2 < b.d

private def IsThin1 (s₁ s₂ s₃ : ℝ) (b : Box) : Prop :=
  s₁ < b.w ∧ 1 - s₂ < b.h ∧ 1 - s₃ < b.d

private def IsThin2 (s₁ s₂ s₃ : ℝ) (b : Box) : Prop :=
  1 - s₁ < b.w ∧ s₂ < b.h ∧ 1 - s₃ < b.d

private def IsThin3 (s₁ s₂ s₃ : ℝ) (b : Box) : Prop :=
  1 - s₁ < b.w ∧ 1 - s₂ < b.h ∧ s₃ < b.d

private def IsPos (s₁ s₂ s₃ : ℝ) (b : Box) : Prop :=
  IsFull s₁ s₂ s₃ b ∨ IsFat b ∨ IsThin1 s₁ s₂ s₃ b ∨ IsThin2 s₁ s₂ s₃ b ∨ IsThin3 s₁ s₂ s₃ b

private lemma pos_dims_gt {s₁ s₂ s₃ : ℝ} (hs₁ : s₁ ≤ 1/2) (hs₂ : s₂ ≤ 1/2) (hs₃ : s₃ ≤ 1/2)
    {b : Box} (hp : IsPos s₁ s₂ s₃ b) :
    s₁ < b.w ∧ s₂ < b.h ∧ s₃ < b.d := by
  rcases hp with h | h | h | h | h
  · exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩
  · exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩
  · exact ⟨h.1, by linarith [h.2.1], by linarith [h.2.2]⟩
  · exact ⟨by linarith [h.1], h.2.1, by linarith [h.2.2]⟩
  · exact ⟨by linarith [h.1], by linarith [h.2.1], h.2.2⟩

private lemma not_sep_of_sums_gt {p q : Placed} (hp : p.InBin) (hq : q.InBin)
    (hw : 1 < p.box.w + q.box.w) (hh : 1 < p.box.h + q.box.h) (hd : 1 < p.box.d + q.box.d) :
    ¬ Sep p q := by
  intro hsep
  rcases hsep with h | h | h | h | h | h <;>
    linarith [hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
              hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2,
              hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1,
              hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2]

private lemma full_conflicts_pos {s₁ s₂ s₃ : ℝ} (hs₁ : s₁ ≤ 1/2) (hs₂ : s₂ ≤ 1/2) (hs₃ : s₃ ≤ 1/2)
    {p q : Placed} (hp : p.InBin) (hq : q.InBin)
    (hfull : IsFull s₁ s₂ s₃ p.box) (hpos : IsPos s₁ s₂ s₃ q.box) : ¬ Sep p q := by
  have hd := pos_dims_gt hs₁ hs₂ hs₃ hpos
  exact not_sep_of_sums_gt hp hq (by linarith [hfull.1, hd.1]) (by linarith [hfull.2.1, hd.2.1])
    (by linarith [hfull.2.2, hd.2.2])

private lemma thin1_conflicts_thin2 {s₁ s₂ s₃ : ℝ} (hs₃ : s₃ ≤ 1/2)
    {p q : Placed} (hp : p.InBin) (hq : q.InBin)
    (h1 : IsThin1 s₁ s₂ s₃ p.box) (h2 : IsThin2 s₁ s₂ s₃ q.box) : ¬ Sep p q :=
  not_sep_of_sums_gt hp hq (by linarith [h1.1, h2.1]) (by linarith [h1.2.1, h2.2.1])
    (by linarith [h1.2.2, h2.2.2])

private lemma thin1_conflicts_thin3 {s₁ s₂ s₃ : ℝ} (hs₂ : s₂ ≤ 1/2)
    {p q : Placed} (hp : p.InBin) (hq : q.InBin)
    (h1 : IsThin1 s₁ s₂ s₃ p.box) (h3 : IsThin3 s₁ s₂ s₃ q.box) : ¬ Sep p q :=
  not_sep_of_sums_gt hp hq (by linarith [h1.1, h3.1]) (by linarith [h1.2.1, h3.2.1])
    (by linarith [h1.2.2, h3.2.2])

private lemma thin2_conflicts_thin3 {s₁ s₂ s₃ : ℝ} (hs₁ : s₁ ≤ 1/2)
    {p q : Placed} (hp : p.InBin) (hq : q.InBin)
    (h2 : IsThin2 s₁ s₂ s₃ p.box) (h3 : IsThin3 s₁ s₂ s₃ q.box) : ¬ Sep p q :=
  not_sep_of_sums_gt hp hq (by linarith [h2.1, h3.1]) (by linarith [h2.2.1, h3.2.1])
    (by linarith [h2.2.2, h3.2.2])

private lemma sep_symm {p q : Placed} (h : Sep p q) : Sep q p := by
  rcases h with h | h | h | h | h | h
  · right; left; exact h
  · left; exact h
  · right; right; right; left; exact h
  · right; right; left; exact h
  · right; right; right; right; right; exact h
  · right; right; right; right; left; exact h

private lemma sep_along_x_of_hd_gt {p q : Placed} (hp : p.InBin) (hq : q.InBin)
    (hsep : Sep p q) (hh : 1 < p.box.h + q.box.h) (hd : 1 < p.box.d + q.box.d) :
    p.x + p.box.w ≤ q.x ∨ q.x + q.box.w ≤ p.x := by
  rcases hsep with h | h | h | h | h | h
  · left; exact h
  · right; exact h
  · exfalso; linarith [hp.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.2.2.1]
  · exfalso; linarith [hp.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.2.2.1]
  · exfalso; linarith [hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2]
  · exfalso; linarith [hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2]

private lemma sep_along_y_of_wd_gt {p q : Placed} (hp : p.InBin) (hq : q.InBin)
    (hsep : Sep p q) (hw : 1 < p.box.w + q.box.w) (hd : 1 < p.box.d + q.box.d) :
    p.y + p.box.h ≤ q.y ∨ q.y + q.box.h ≤ p.y := by
  rcases hsep with h | h | h | h | h | h
  · exfalso; linarith [hp.2.2.2.1, hp.2.2.2.2.2.2.1, hq.2.2.2.1, hq.2.2.2.2.2.2.1]
  · exfalso; linarith [hp.2.2.2.1, hp.2.2.2.2.2.2.1, hq.2.2.2.1, hq.2.2.2.2.2.2.1]
  · left; exact h
  · right; exact h
  · exfalso; linarith [hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2]
  · exfalso; linarith [hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2]

private lemma sep_along_z_of_wh_gt {p q : Placed} (hp : p.InBin) (hq : q.InBin)
    (hsep : Sep p q) (hw : 1 < p.box.w + q.box.w) (hh : 1 < p.box.h + q.box.h) :
    p.z + p.box.d ≤ q.z ∨ q.z + q.box.d ≤ p.z := by
  rcases hsep with h | h | h | h | h | h
  · exfalso; linarith [hp.2.2.2.1, hp.2.2.2.2.2.2.1, hq.2.2.2.1, hq.2.2.2.2.2.2.1]
  · exfalso; linarith [hp.2.2.2.1, hp.2.2.2.2.2.2.1, hq.2.2.2.1, hq.2.2.2.2.2.2.1]
  · exfalso; linarith [hp.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.2.2.1]
  · exfalso; linarith [hp.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.2.2.1]
  · left; exact h
  · right; exact h

private lemma pairwise_mem_sep {P : List Placed} (hpw : P.Pairwise Sep)
    {p q : Placed} (hp : p ∈ P) (hq : q ∈ P) (hne : p ≠ q) : Sep p q := by
  induction P with
  | nil => simp at hp
  | cons a t ih =>
    rw [List.pairwise_cons] at hpw
    simp only [List.mem_cons] at hp hq
    rcases hp with rfl | hpt
    · rcases hq with rfl | hqt
      · exact absurd rfl hne
      · exact hpw.1 q hqt
    · rcases hq with rfl | hqt
      · exact sep_symm (hpw.1 p hpt)
      · exact ih hpw.2 hpt hqt

private lemma sum_map_filter_eq {α : Type*} (L : List α) (Q : α → Prop) [DecidablePred Q]
    (f : α → ℝ) (h0 : ∀ x ∈ L, ¬ Q x → f x = 0) :
    (L.map f).sum = ((L.filter Q).map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases hQa : Q a
    · simp only [decide_eq_true hQa, ↓reduceIte, List.map_cons, List.sum_cons]
      rw [ih (fun x hx => h0 x (by simp [hx]))]
    · simp only [decide_eq_false hQa, Bool.false_eq_true, ↓reduceIte]
      rw [h0 a (by simp) hQa, zero_add, ih (fun x hx => h0 x (by simp [hx]))]

/-- **Main Theorem (General Non-Voxel 3D-DFF Lifting Operator):**
For ANY thresholds `0 < s₁, s₂, s₃ ≤ 1/2` and ANY three 1D DFFs `u₁, u₂, u₃ : ℝ → ℝ`
(with ZERO monotonicity requirement), `PhiGuarded s₁ s₂ s₃ u₁ u₂ u₃` is a valid 3D-DFF! -/
theorem Phi_valid {s₁ s₂ s₃ : ℝ}
    (hs₁0 : 0 < s₁) (hs₁ : s₁ ≤ 1/2)
    (hs₂0 : 0 < s₂) (hs₂ : s₂ ≤ 1/2)
    (hs₃0 : 0 < s₃) (hs₃ : s₃ ≤ 1/2)
    {u₁ u₂ u₃ : ℝ → ℝ} (hu₁ : IsDFF1D u₁) (hu₂ : IsDFF1D u₂) (hu₃ : IsDFF1D u₃) :
    Valid3DDFF (PhiGuarded s₁ s₂ s₃ u₁ u₂ u₃) := by
  have hPhi_nonneg : ∀ b : Box, b.w ≤ 1 → b.h ≤ 1 → b.d ≤ 1 → 0 ≤ Phi s₁ s₂ s₃ u₁ u₂ u₃ b := by
    intro b hw1 hh1 hd1
    unfold Phi
    split_ifs with h1 h2 h3 h4 h5
    · norm_num
    · exact le_min (hu₁.1 b.w (by linarith [h2.1]) hw1)
        (le_min (hu₂.1 b.h (by linarith [h2.2.1]) hh1) (hu₃.1 b.d (by linarith [h2.2.2]) hd1))
    · exact hu₁.1 b.w (by linarith [h3.1]) hw1
    · exact hu₂.1 b.h (by linarith [h4.2.1]) hh1
    · exact hu₃.1 b.d (by linarith [h5.2.2]) hd1
    · linarith
  refine ⟨?_, ?_⟩
  · intro b
    unfold PhiGuarded
    split_ifs with hb
    · exact hPhi_nonneg b hb.1 hb.2.1 hb.2.2
    · linarith
  · intro P hP
    have hguard : (P.map (fun p => PhiGuarded s₁ s₂ s₃ u₁ u₂ u₃ p.box)).sum =
        (P.map (fun p => Phi s₁ s₂ s₃ u₁ u₂ u₃ p.box)).sum := by
      apply sum_map_eq_of_forall
      intro p hp
      have hb := hP.1 p hp
      unfold PhiGuarded
      have h1 : p.box.w ≤ 1 ∧ p.box.h ≤ 1 ∧ p.box.d ≤ 1 :=
        ⟨by linarith [hb.2.2.2.1, hb.2.2.2.2.2.2.1],
         by linarith [hb.2.2.2.2.1, hb.2.2.2.2.2.2.2.1],
         by linarith [hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2]⟩
      exact ite_true_of h1
    rw [hguard]
    classical
    let Q := P.filter (fun p => IsPos s₁ s₂ s₃ p.box)
    have hQ_sub : ∀ p ∈ Q, p ∈ P := fun p hp => (List.mem_filter.mp hp).1
    have hQ_pos : ∀ p ∈ Q, IsPos s₁ s₂ s₃ p.box := fun p hp => of_decide_eq_true (List.mem_filter.mp hp).2
    have hQ_in : ∀ p ∈ Q, p.InBin := fun p hp => hP.1 p (hQ_sub p hp)
    have hQ_pw : Q.Pairwise Sep := hP.2.filter _
    have hsum_eq : (P.map (fun p => Phi s₁ s₂ s₃ u₁ u₂ u₃ p.box)).sum =
        (Q.map (fun p => Phi s₁ s₂ s₃ u₁ u₂ u₃ p.box)).sum := by
      apply sum_map_filter_eq
      intro p _ hnot
      unfold Phi
      have h1 : ¬ (1 - s₁ < p.box.w ∧ 1 - s₂ < p.box.h ∧ 1 - s₃ < p.box.d) := fun h => hnot (Or.inl h)
      have h2 : ¬ (1/2 < p.box.w ∧ 1/2 < p.box.h ∧ 1/2 < p.box.d) := fun h => hnot (Or.inr (Or.inl h))
      have h3 : ¬ (s₁ < p.box.w ∧ 1 - s₂ < p.box.h ∧ 1 - s₃ < p.box.d) := fun h => hnot (Or.inr (Or.inr (Or.inl h)))
      have h4 : ¬ (1 - s₁ < p.box.w ∧ s₂ < p.box.h ∧ 1 - s₃ < p.box.d) := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inl h))))
      have h5 : ¬ (1 - s₁ < p.box.w ∧ 1 - s₂ < p.box.h ∧ s₃ < p.box.d) := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr h))))
      rw [ite_false_of h1, ite_false_of h2, ite_false_of h3, ite_false_of h4, ite_false_of h5]
    rw [hsum_eq]
    by_cases hfull : ∃ p ∈ Q, IsFull s₁ s₂ s₃ p.box
    · rcases hfull with ⟨p₀, hp₀, hfull₀⟩
      cases hQeq : Q with
      | nil => simp
      | cons a t =>
        have hnil : t = [] := by
          cases t with
          | nil => rfl
          | cons b t' =>
            exfalso
            rw [hQeq] at hp₀ hQ_pw hQ_in hQ_pos
            have ⟨ha_sep, _⟩ := List.pairwise_cons.mp hQ_pw
            have hab : Sep a b := ha_sep b (by simp)
            simp only [List.mem_cons] at hp₀
            rcases hp₀ with hpa | hmem
            · subst hpa
              exact full_conflicts_pos hs₁ hs₂ hs₃ (hQ_in p₀ (by simp)) (hQ_in b (by simp))
                hfull₀ (hQ_pos b (by simp)) hab
            · rcases hmem with hpb | hmem'
              · subst hpb
                exact full_conflicts_pos hs₁ hs₂ hs₃ (hQ_in p₀ (by simp)) (hQ_in a (by simp))
                  hfull₀ (hQ_pos a (by simp)) (sep_symm hab)
              · exact full_conflicts_pos hs₁ hs₂ hs₃ (hQ_in p₀ (by simp [hmem'])) (hQ_in a (by simp))
                  hfull₀ (hQ_pos a (by simp)) (sep_symm (ha_sep p₀ (by simp [hmem'])))
        subst hnil
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [hQeq] at hp₀
        simp only [List.mem_singleton] at hp₀
        subst hp₀
        unfold Phi
        unfold IsFull at hfull₀; rw [ite_true_of hfull₀]
    · push Not at hfull
      have bound_x : (∀ p ∈ Q, IsFat p.box ∨ IsThin1 s₁ s₂ s₃ p.box) →
          (Q.map (fun p => Phi s₁ s₂ s₃ u₁ u₂ u₃ p.box)).sum ≤ 1 := by
        intro hall
        have hle_u1 : (Q.map (fun p => Phi s₁ s₂ s₃ u₁ u₂ u₃ p.box)).sum ≤
            (Q.map (fun p => u₁ p.box.w)).sum := by
          apply sum_map_le_sum_map
          intro p hp
          have hnf := hfull p hp
          unfold Phi
          unfold IsFull at hnf; rw [ite_false_of hnf]
          by_cases h2 : 1/2 < p.box.w ∧ 1/2 < p.box.h ∧ 1/2 < p.box.d
          · rw [ite_true_of h2]
            exact min_le_left _ _
          · rw [ite_false_of h2]
            have h3 : s₁ < p.box.w ∧ 1 - s₂ < p.box.h ∧ 1 - s₃ < p.box.d := by
              rcases hall p hp with hf | ht1
              · exact absurd hf h2
              · exact ht1
            rw [ite_true_of h3]
        have hsum_w : (Q.map (fun p => p.box.w)).sum ≤ 1 := by
          have h1d := sep1d_sum_le 0 1 (by norm_num) (Q.map (fun p => (p.x, p.box.w)))
            (by
              intro iv hiv
              rcases List.mem_map.mp hiv with ⟨p, hp, rfl⟩
              have hb := hQ_in p hp
              exact ⟨hb.2.2.2.1, hb.1, hb.2.2.2.2.2.2.1⟩)
            (by
              rw [List.pairwise_map]
              refine (pairwise_with_mem (fun _ h => h) hQ_pw).imp ?_
              intro p q ⟨hp, hq, hsep⟩
              have hd_p : 1/2 < p.box.h ∧ 1/2 < p.box.d := by
                rcases hall p hp with hf | ht1
                · exact ⟨hf.2.1, hf.2.2⟩
                · exact ⟨by linarith [ht1.2.1], by linarith [ht1.2.2]⟩
              have hd_q : 1/2 < q.box.h ∧ 1/2 < q.box.d := by
                rcases hall q hq with hf | ht1
                · exact ⟨hf.2.1, hf.2.2⟩
                · exact ⟨by linarith [ht1.2.1], by linarith [ht1.2.2]⟩
              exact sep_along_x_of_hd_gt (hQ_in p hp) (hQ_in q hq) hsep
                (by linarith [hd_p.1, hd_q.1]) (by linarith [hd_p.2, hd_q.2]))
          rw [List.map_map] at h1d
          simpa [Function.comp_def] using h1d
        have hu1_le : ((Q.map (fun p => p.box.w)).map u₁).sum ≤ 1 := by
          apply hu₁.2
          · intro x hx
            rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
            have hb := hQ_in p hp
            exact ⟨le_of_lt hb.1, by linarith [hb.2.2.2.1, hb.2.2.2.2.2.2.1]⟩
          · exact hsum_w
        rw [List.map_map] at hu1_le
        exact hle_u1.trans hu1_le
      have bound_y : (∀ p ∈ Q, IsFat p.box ∨ IsThin2 s₁ s₂ s₃ p.box) →
          (Q.map (fun p => Phi s₁ s₂ s₃ u₁ u₂ u₃ p.box)).sum ≤ 1 := by
        intro hall
        have hle_u2 : (Q.map (fun p => Phi s₁ s₂ s₃ u₁ u₂ u₃ p.box)).sum ≤
            (Q.map (fun p => u₂ p.box.h)).sum := by
          apply sum_map_le_sum_map
          intro p hp
          have hnf := hfull p hp
          unfold Phi
          unfold IsFull at hnf; rw [ite_false_of hnf]
          by_cases h2 : 1/2 < p.box.w ∧ 1/2 < p.box.h ∧ 1/2 < p.box.d
          · rw [ite_true_of h2]
            exact (min_le_right _ _).trans (min_le_left _ _)
          · rw [ite_false_of h2]
            have h4 : 1 - s₁ < p.box.w ∧ s₂ < p.box.h ∧ 1 - s₃ < p.box.d := by
              rcases hall p hp with hf | ht2
              · exact absurd hf h2
              · exact ht2
            have h3 : ¬ (s₁ < p.box.w ∧ 1 - s₂ < p.box.h ∧ 1 - s₃ < p.box.d) :=
              fun ht1 => hnf ⟨h4.1, ht1.2.1, ht1.2.2⟩
            rw [ite_false_of h3, ite_true_of h4]
        have hsum_h : (Q.map (fun p => p.box.h)).sum ≤ 1 := by
          have h1d := sep1d_sum_le 0 1 (by norm_num) (Q.map (fun p => (p.y, p.box.h)))
            (by
              intro iv hiv
              rcases List.mem_map.mp hiv with ⟨p, hp, rfl⟩
              have hb := hQ_in p hp
              exact ⟨hb.2.2.2.2.1, hb.2.1, hb.2.2.2.2.2.2.2.1⟩)
            (by
              rw [List.pairwise_map]
              refine (pairwise_with_mem (fun _ h => h) hQ_pw).imp ?_
              intro p q ⟨hp, hq, hsep⟩
              have wd_p : 1/2 < p.box.w ∧ 1/2 < p.box.d := by
                rcases hall p hp with hf | ht2
                · exact ⟨hf.1, hf.2.2⟩
                · exact ⟨by linarith [ht2.1], by linarith [ht2.2.2]⟩
              have wd_q : 1/2 < q.box.w ∧ 1/2 < q.box.d := by
                rcases hall q hq with hf | ht2
                · exact ⟨hf.1, hf.2.2⟩
                · exact ⟨by linarith [ht2.1], by linarith [ht2.2.2]⟩
              exact sep_along_y_of_wd_gt (hQ_in p hp) (hQ_in q hq) hsep
                (by linarith [wd_p.1, wd_q.1]) (by linarith [wd_p.2, wd_q.2]))
          rw [List.map_map] at h1d
          simpa [Function.comp_def] using h1d
        have hu2_le : ((Q.map (fun p => p.box.h)).map u₂).sum ≤ 1 := by
          apply hu₂.2
          · intro x hx
            rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
            have hb := hQ_in p hp
            exact ⟨le_of_lt hb.2.1, by linarith [hb.2.2.2.2.1, hb.2.2.2.2.2.2.2.1]⟩
          · exact hsum_h
        rw [List.map_map] at hu2_le
        exact hle_u2.trans hu2_le
      have bound_z : (∀ p ∈ Q, IsFat p.box ∨ IsThin3 s₁ s₂ s₃ p.box) →
          (Q.map (fun p => Phi s₁ s₂ s₃ u₁ u₂ u₃ p.box)).sum ≤ 1 := by
        intro hall
        have hle_u3 : (Q.map (fun p => Phi s₁ s₂ s₃ u₁ u₂ u₃ p.box)).sum ≤
            (Q.map (fun p => u₃ p.box.d)).sum := by
          apply sum_map_le_sum_map
          intro p hp
          have hnf := hfull p hp
          unfold Phi
          unfold IsFull at hnf; rw [ite_false_of hnf]
          by_cases h2 : 1/2 < p.box.w ∧ 1/2 < p.box.h ∧ 1/2 < p.box.d
          · rw [ite_true_of h2]
            exact (min_le_right _ _).trans (min_le_right _ _)
          · rw [ite_false_of h2]
            have h5 : 1 - s₁ < p.box.w ∧ 1 - s₂ < p.box.h ∧ s₃ < p.box.d := by
              rcases hall p hp with hf | ht3
              · exact absurd hf h2
              · exact ht3
            have h3 : ¬ (s₁ < p.box.w ∧ 1 - s₂ < p.box.h ∧ 1 - s₃ < p.box.d) :=
              fun ht1 => hnf ⟨h5.1, ht1.2.1, ht1.2.2⟩
            have h4 : ¬ (1 - s₁ < p.box.w ∧ s₂ < p.box.h ∧ 1 - s₃ < p.box.d) :=
              fun ht2 => hnf ⟨ht2.1, h5.2.1, ht2.2.2⟩
            rw [ite_false_of h3, ite_false_of h4, ite_true_of h5]
        have hsum_d : (Q.map (fun p => p.box.d)).sum ≤ 1 := by
          have h1d := sep1d_sum_le 0 1 (by norm_num) (Q.map (fun p => (p.z, p.box.d)))
            (by
              intro iv hiv
              rcases List.mem_map.mp hiv with ⟨p, hp, rfl⟩
              have hb := hQ_in p hp
              exact ⟨hb.2.2.2.2.2.1, hb.2.2.1, hb.2.2.2.2.2.2.2.2⟩)
            (by
              rw [List.pairwise_map]
              refine (pairwise_with_mem (fun _ h => h) hQ_pw).imp ?_
              intro p q ⟨hp, hq, hsep⟩
              have wh_p : 1/2 < p.box.w ∧ 1/2 < p.box.h := by
                rcases hall p hp with hf | ht3
                · exact ⟨hf.1, hf.2.1⟩
                · exact ⟨by linarith [ht3.1], by linarith [ht3.2.1]⟩
              have wh_q : 1/2 < q.box.w ∧ 1/2 < q.box.h := by
                rcases hall q hq with hf | ht3
                · exact ⟨hf.1, hf.2.1⟩
                · exact ⟨by linarith [ht3.1], by linarith [ht3.2.1]⟩
              exact sep_along_z_of_wh_gt (hQ_in p hp) (hQ_in q hq) hsep
                (by linarith [wh_p.1, wh_q.1]) (by linarith [wh_p.2, wh_q.2]))
          rw [List.map_map] at h1d
          simpa [Function.comp_def] using h1d
        have hu3_le : ((Q.map (fun p => p.box.d)).map u₃).sum ≤ 1 := by
          apply hu₃.2
          · intro x hx
            rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
            have hb := hQ_in p hp
            exact ⟨le_of_lt hb.2.2.1, by linarith [hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2]⟩
          · exact hsum_d
        rw [List.map_map] at hu3_le
        exact hle_u3.trans hu3_le
      by_cases ht1 : ∃ p ∈ Q, IsThin1 s₁ s₂ s₃ p.box
      · rcases ht1 with ⟨p₁, hp₁, hthin₁⟩
        apply bound_x
        intro q hq
        rcases hQ_pos q hq with hfl | hft | h1 | h2 | h3
        · exact absurd hfl (hfull q hq)
        · exact Or.inl hft
        · exact Or.inr h1
        · exfalso
          by_cases heq : p₁ = q
          · subst heq; exact hfull p₁ hp₁ ⟨h2.1, hthin₁.2.1, hthin₁.2.2⟩
          · exact thin1_conflicts_thin2 hs₃ (hQ_in p₁ hp₁) (hQ_in q hq) hthin₁ h2
              (pairwise_mem_sep hQ_pw hp₁ hq heq)
        · exfalso
          by_cases heq : p₁ = q
          · subst heq; exact hfull p₁ hp₁ ⟨h3.1, hthin₁.2.1, hthin₁.2.2⟩
          · exact thin1_conflicts_thin3 hs₂ (hQ_in p₁ hp₁) (hQ_in q hq) hthin₁ h3
              (pairwise_mem_sep hQ_pw hp₁ hq heq)
      · by_cases ht2 : ∃ p ∈ Q, IsThin2 s₁ s₂ s₃ p.box
        · rcases ht2 with ⟨p₂, hp₂, hthin₂⟩
          apply bound_y
          intro q hq
          rcases hQ_pos q hq with hfl | hft | h1 | h2 | h3
          · exact absurd hfl (hfull q hq)
          · exact Or.inl hft
          · exact absurd ⟨q, hq, h1⟩ ht1
          · exact Or.inr h2
          · exfalso
            by_cases heq : p₂ = q
            · subst heq; exact hfull p₂ hp₂ ⟨hthin₂.1, h3.2.1, hthin₂.2.2⟩
            · exact thin2_conflicts_thin3 hs₁ (hQ_in p₂ hp₂) (hQ_in q hq) hthin₂ h3
                (pairwise_mem_sep hQ_pw hp₂ hq heq)
        · apply bound_z
          intro q hq
          rcases hQ_pos q hq with hfl | hft | h1 | h2 | h3
          · exact absurd hfl (hfull q hq)
          · exact Or.inl hft
          · exact absurd ⟨q, hq, h1⟩ ht1
          · exact absurd ⟨q, hq, h2⟩ ht2
          · exact Or.inr h3

/-- Symmetric `PhiGuarded` (`s₁ = s₂ = s₃ = s`, `u₁ = u₂ = u₃ = u`) is `S₃`-symmetric,
hence valid simultaneously for fixed-orientation AND full 90°-rotatable 3D bin packing! -/
theorem Phi_sym_S3Sym (s : ℝ) (u : ℝ → ℝ) :
    IsS3Sym (PhiGuarded s s s u u u) := by
  intro b b' hrot
  have swap_hd : ∀ x y z : ℝ, Phi s s s u u u ⟨x, y, z⟩ = Phi s s s u u u ⟨x, z, y⟩ := by
    intro x y z
    unfold Phi
    by_cases hf : 1 - s < x ∧ 1 - s < y ∧ 1 - s < z
    · rw [ite_true_of hf, ite_true_of ⟨hf.1, hf.2.2, hf.2.1⟩]
    · have hf' : ¬ (1 - s < x ∧ 1 - s < z ∧ 1 - s < y) := fun h => hf ⟨h.1, h.2.2, h.2.1⟩
      rw [ite_false_of hf, ite_false_of hf']
      by_cases hfat : 1/2 < x ∧ 1/2 < y ∧ 1/2 < z
      · rw [ite_true_of hfat, ite_true_of ⟨hfat.1, hfat.2.2, hfat.2.1⟩, min_comm (u y) (u z)]
      · have hfat' : ¬ (1/2 < x ∧ 1/2 < z ∧ 1/2 < y) := fun h => hfat ⟨h.1, h.2.2, h.2.1⟩
        rw [ite_false_of hfat, ite_false_of hfat']
        by_cases t1 : s < x ∧ 1 - s < y ∧ 1 - s < z
        · rw [ite_true_of t1, ite_true_of ⟨t1.1, t1.2.2, t1.2.1⟩]
        · have t1' : ¬ (s < x ∧ 1 - s < z ∧ 1 - s < y) := fun h => t1 ⟨h.1, h.2.2, h.2.1⟩
          rw [ite_false_of t1, ite_false_of t1']
          by_cases t2 : 1 - s < x ∧ s < y ∧ 1 - s < z
          · have nt2' : ¬ (1 - s < x ∧ s < z ∧ 1 - s < y) := fun h => hf ⟨t2.1, h.2.2, t2.2.2⟩
            rw [ite_true_of t2, ite_false_of nt2', ite_true_of ⟨t2.1, t2.2.2, t2.2.1⟩]
          · by_cases t3 : 1 - s < x ∧ 1 - s < y ∧ s < z
            · rw [ite_false_of t2, ite_true_of t3, ite_true_of ⟨t3.1, t3.2.2, t3.2.1⟩]
            · have nt2' : ¬ (1 - s < x ∧ s < z ∧ 1 - s < y) := fun h => t3 ⟨h.1, h.2.2, h.2.1⟩
              have nt3' : ¬ (1 - s < x ∧ 1 - s < z ∧ s < y) := fun h => t2 ⟨h.1, h.2.2, h.2.1⟩
              rw [ite_false_of t2, ite_false_of t3, ite_false_of nt2', ite_false_of nt3']
  have swap_wh : ∀ x y z : ℝ, Phi s s s u u u ⟨x, y, z⟩ = Phi s s s u u u ⟨y, x, z⟩ := by
    intro x y z
    unfold Phi
    by_cases hf : 1 - s < x ∧ 1 - s < y ∧ 1 - s < z
    · rw [ite_true_of hf, ite_true_of ⟨hf.2.1, hf.1, hf.2.2⟩]
    · have hf' : ¬ (1 - s < y ∧ 1 - s < x ∧ 1 - s < z) := fun h => hf ⟨h.2.1, h.1, h.2.2⟩
      rw [ite_false_of hf, ite_false_of hf']
      by_cases hfat : 1/2 < x ∧ 1/2 < y ∧ 1/2 < z
      · rw [ite_true_of hfat, ite_true_of ⟨hfat.2.1, hfat.1, hfat.2.2⟩, min_left_comm]
      · have hfat' : ¬ (1/2 < y ∧ 1/2 < x ∧ 1/2 < z) := fun h => hfat ⟨h.2.1, h.1, h.2.2⟩
        rw [ite_false_of hfat, ite_false_of hfat']
        by_cases t1 : s < x ∧ 1 - s < y ∧ 1 - s < z
        · have nt1' : ¬ (s < y ∧ 1 - s < x ∧ 1 - s < z) := fun h => hf ⟨h.2.1, t1.2.1, t1.2.2⟩
          rw [ite_true_of t1, ite_false_of nt1', ite_true_of ⟨t1.2.1, t1.1, t1.2.2⟩]
        · by_cases t2 : 1 - s < x ∧ s < y ∧ 1 - s < z
          · rw [ite_false_of t1, ite_true_of t2, ite_true_of ⟨t2.2.1, t2.1, t2.2.2⟩]
          · have nt1' : ¬ (s < y ∧ 1 - s < x ∧ 1 - s < z) := fun h => t2 ⟨h.2.1, h.1, h.2.2⟩
            have nt2' : ¬ (1 - s < y ∧ s < x ∧ 1 - s < z) := fun h => t1 ⟨h.2.1, h.1, h.2.2⟩
            rw [ite_false_of t1, ite_false_of t2, ite_false_of nt1', ite_false_of nt2']
            by_cases t3 : 1 - s < x ∧ 1 - s < y ∧ s < z
            · rw [ite_true_of t3, ite_true_of ⟨t3.2.1, t3.1, t3.2.2⟩]
            · have nt3' : ¬ (1 - s < y ∧ 1 - s < x ∧ s < z) := fun h => t3 ⟨h.2.1, h.1, h.2.2⟩
              rw [ite_false_of t3, ite_false_of nt3']
  have guard_swap_hd : ∀ x y z : ℝ, PhiGuarded s s s u u u ⟨x, y, z⟩ = PhiGuarded s s s u u u ⟨x, z, y⟩ := by
    intro x y z
    unfold PhiGuarded
    by_cases h : x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1
    · rw [ite_true_of h, ite_true_of ⟨h.1, h.2.2, h.2.1⟩]
      exact swap_hd x y z
    · have h' : ¬ (x ≤ 1 ∧ z ≤ 1 ∧ y ≤ 1) := fun h0 => h ⟨h0.1, h0.2.2, h0.2.1⟩
      rw [ite_false_of h, ite_false_of h']
  have guard_swap_wh : ∀ x y z : ℝ, PhiGuarded s s s u u u ⟨x, y, z⟩ = PhiGuarded s s s u u u ⟨y, x, z⟩ := by
    intro x y z
    unfold PhiGuarded
    by_cases h : x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1
    · rw [ite_true_of h, ite_true_of ⟨h.2.1, h.1, h.2.2⟩]
      exact swap_wh x y z
    · have h' : ¬ (y ≤ 1 ∧ x ≤ 1 ∧ z ≤ 1) := fun h0 => h ⟨h0.2.1, h0.1, h0.2.2⟩
      rw [ite_false_of h, ite_false_of h']
  rcases hrot with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact (guard_swap_hd b.w b.h b.d).symm
  · exact (guard_swap_wh b.w b.h b.d).symm
  · calc PhiGuarded s s s u u u ⟨b.h, b.d, b.w⟩
        = PhiGuarded s s s u u u ⟨b.h, b.w, b.d⟩ := guard_swap_hd b.h b.d b.w
      _ = PhiGuarded s s s u u u ⟨b.w, b.h, b.d⟩ := guard_swap_wh b.h b.w b.d
  · calc PhiGuarded s s s u u u ⟨b.d, b.w, b.h⟩
        = PhiGuarded s s s u u u ⟨b.w, b.d, b.h⟩ := guard_swap_wh b.d b.w b.h
      _ = PhiGuarded s s s u u u ⟨b.w, b.h, b.d⟩ := guard_swap_hd b.w b.d b.h
  · calc PhiGuarded s s s u u u ⟨b.d, b.h, b.w⟩
        = PhiGuarded s s s u u u ⟨b.h, b.d, b.w⟩ := guard_swap_wh b.d b.h b.w
      _ = PhiGuarded s s s u u u ⟨b.h, b.w, b.d⟩ := guard_swap_hd b.h b.d b.w
      _ = PhiGuarded s s s u u u ⟨b.w, b.h, b.d⟩ := guard_swap_wh b.h b.w b.d

private lemma filter_sum_le {L : List ℝ} (Q : ℝ → Prop) [DecidablePred Q]
    (hnn : ∀ x ∈ L, 0 ≤ x) : (L.filter Q).sum ≤ L.sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.sum_cons]
    have ha := hnn a (by simp)
    have ht := ih (fun x hx => hnn x (by simp [hx]))
    split_ifs
    · simp only [List.sum_cons]; linarith
    · linarith

lemma uThird_isDFF1D : IsDFF1D uThird := by
  refine ⟨?_, ?_⟩
  · intro x _ _
    unfold uThird
    split_ifs <;> norm_num
  · intro S hS hsum
    classical
    let T := S.filter (fun x => (1/3 : ℝ) < x)
    have hT_gt : ∀ x ∈ T, (1/3 : ℝ) < x := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
    have hT_sum_le : T.sum ≤ S.sum := filter_sum_le _ (fun x hx => (hS x hx).1)
    have hmap_eq : (S.map uThird).sum = (T.length : ℝ) * (1/2) := by
      have h1 : (S.map uThird).sum = (T.map uThird).sum := by
        apply sum_map_filter_eq
        intro x _ hnot
        unfold uThird
        exact ite_false_of hnot
      rw [h1]
      have h2 : (T.map uThird).sum = (T.map (fun _ => (1/2 : ℝ))).sum := by
        apply sum_map_eq_of_forall
        intro x hx
        unfold uThird
        exact ite_true_of (hT_gt x hx)
      rw [h2]
      clear h1 h2 hT_gt hT_sum_le hsum hS
      induction T with
      | nil => simp
      | cons _ t ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
        ring
    have hlen_le : T.length ≤ 2 := by
      by_contra hgt
      have h3 : 3 ≤ T.length := by omega
      have hsum_gt : (T.length : ℝ) * (1/3) < T.sum := by
        clear hmap_eq hT_sum_le hsum hS hgt
        cases hTeq : T with
        | nil => simp [hTeq] at h3
        | cons a t =>
          rw [hTeq] at hT_gt
          have ha : (1/3 : ℝ) < a := hT_gt a (by simp)
          have ht_ge : (t.length : ℝ) * (1/3) ≤ t.sum := by
            have htg : ∀ x ∈ t, (1/3 : ℝ) < x := fun x hx => hT_gt x (by simp [hx])
            clear ha h3 hTeq hT_gt
            induction t with
            | nil => simp
            | cons b s ih =>
              simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.sum_cons]
              have hb := htg b (by simp)
              have hs := ih (fun x hx => htg x (by simp [hx]))
              linarith
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.sum_cons]
          linarith
      have h3r : (3 : ℝ) ≤ (T.length : ℝ) := by exact_mod_cast h3
      linarith
    have hlen_r : (T.length : ℝ) ≤ 2 := by exact_mod_cast hlen_le
    linarith

theorem Fstar_valid : Valid3DDFF Fstar :=
  Phi_valid (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    uThird_isDFF1D uThird_isDFF1D uThird_isDFF1D

theorem Fstar_S3Sym : IsS3Sym Fstar :=
  Phi_sym_S3Sym (1/3) uThird

end NonSep3DDFF
