/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under Apache-2.0 license.
-/
module

public import NonSep3DDFF.LiftingOperator
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Hierarchy Inclusions: `conv(Sep₁D) ⊆ Meas₃D ⊆ DFF₃D`

Proves by constructive 1D greedy interval peeling (applied coordinate-wise along `x`, `y`, `z`)
that every finite convex combination of guarded separable 1D-product DFFs is measure-induced
by an explicit `CubeMeasure`, completing both inclusions of the three-tier hierarchy:
`conv(Sep₁D) ⊆ Meas₃D ⊆ DFF₃D` (alongside the Borel sub-probability measure inclusion).
-/

@[expose] public section

noncomputable section

namespace NonSep3DDFF

open scoped BigOperators

/-! ### Part 1: Constructive 1D Fractional Interval Packing Bound -/

/-- A 1D open interval `(a, a + len)` inside `[0, 1]` with strictly positive length. -/
private structure Intv1D where
  a : ℝ
  len : ℝ
  hlen : 0 < len
  ha0 : 0 ≤ a
  hab1 : a + len ≤ 1

/-- Sorted list indexing helper: strictly increasing list implies no element lies strictly
between consecutive entries `pts[k]` and `pts[k+1]`. -/
private lemma sorted_lt_no_between {pts : List ℝ} (hsort : pts.Pairwise (· < ·))
    {k : ℕ} (hk : k + 1 < pts.length) {x : ℝ} (hx : x ∈ pts) :
    x ≤ pts[k] ∨ pts[k + 1] ≤ x := by
  rcases List.getElem_of_mem hx with ⟨j, hj, rfl⟩
  by_cases hjk : j ≤ k
  · left
    rcases lt_or_eq_of_le hjk with hlt | rfl
    · exact le_of_lt (List.pairwise_iff_getElem.mp hsort j k hj (by omega) hlt)
    · exact le_rfl
  · right
    have hkj : k + 1 ≤ j := by omega
    rcases lt_or_eq_of_le hkj with hlt | rfl
    · exact le_of_lt (List.pairwise_iff_getElem.mp hsort (k + 1) j hk hj hlt)
    · exact le_rfl

/-- Elementary segment `k` of sorted endpoints `pts` is covered by interval `iv`. -/
private def segCovered (pts : List ℝ) (iv : Intv1D) (k : ℕ) (hk : k + 1 < pts.length) : Prop :=
  iv.a ≤ pts[k] ∧ pts[k + 1] ≤ iv.a + iv.len

/-- If both endpoints of `iv` belong to strictly sorted `pts`, then `iv` contains the midpoint
of segment `k` iff `iv` covers the entire segment `[pts[k], pts[k+1]]`. -/
private lemma in_open_mid_iff_segCovered {pts : List ℝ} (hsort : pts.Pairwise (· < ·))
    (iv : Intv1D) (ha : iv.a ∈ pts) (hb : iv.a + iv.len ∈ pts)
    {k : ℕ} (hk : k + 1 < pts.length) :
    (iv.a < (pts[k] + pts[k + 1]) / 2 ∧ (pts[k] + pts[k + 1]) / 2 < iv.a + iv.len) ↔
      segCovered pts iv k hk := by
  have hlt : pts[k] < pts[k + 1] :=
    List.pairwise_iff_getElem.mp hsort k (k + 1) (by omega) hk (by omega)
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · rcases sorted_lt_no_between hsort hk ha with h | h
      · exact h
      · linarith
    · rcases sorted_lt_no_between hsort hk hb with h | h
      · linarith
      · exact h
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

/-- Helper relating `Finset.sum` to `List.sum` over `S.toList`. -/
private lemma finset_sum_eq_toList_map_sum {α : Type*} (S : Finset α) (f : α → ℝ) :
    ∑ i ∈ S, f i = (S.toList.map f).sum := by
  have h1 : ∑ i ∈ S, f i = (S.val.map f).sum := rfl
  rw [h1]
  have h2 : (S.toList : Multiset α) = S.val := Finset.coe_toList S
  rw [← h2, Multiset.map_coe, Multiset.sum_coe]

/-- Helper relating `∑ i : Fin L.length, g L[i]` to `(L.map g).sum`. -/
private lemma fin_sum_eq_list_map_sum {α : Type*} (L : List α) (g : α → ℝ) :
    (∑ i : Fin L.length, g (L[i.1]'i.2)) = (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    change (∑ i : Fin (t.length + 1), g ((a :: t)[i.1]'(by simpa using i.2))) = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, List.map_cons, List.sum_cons, ih]

/-- Pairwise separated intervals in `[0, 1]` have total length `≤ 1` and `u`-sum `≤ 1`. -/
private lemma dff1d_sum_le_one_of_pairwise_sep {n : ℕ} (I : Fin n → Intv1D)
    {u : ℝ → ℝ} (hu : IsDFF1D u) {S : Finset (Fin n)}
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (I i).a + (I i).len ≤ (I j).a ∨ (I j).a + (I j).len ≤ (I i).a) :
    ∑ i ∈ S, u (I i).len ≤ 1 := by
  classical
  have hlen_sub : ((S.toList.map (fun i => ((I i).a, (I i).len))).map Prod.snd).sum ≤ 1 - 0 := by
    apply sep1d_sum_le 0 1 (by norm_num)
    · intro x hx
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      exact ⟨(I i).ha0, (I i).hlen, (I i).hab1⟩
    · rw [List.pairwise_map]
      have hnd : S.toList.Nodup := Finset.nodup_toList S
      rw [List.pairwise_iff_getElem]
      intro p q hp hq hpq
      have hip : S.toList[p] ∈ S := Finset.mem_toList.mp (List.getElem_mem hp)
      have hiq : S.toList[q] ∈ S := Finset.mem_toList.mp (List.getElem_mem hq)
      have hne : S.toList[p] ≠ S.toList[q] := by
        intro heq
        exact absurd (List.Nodup.getElem_inj_iff hnd |>.mp heq) (Nat.ne_of_lt hpq)
      exact hsep _ hip _ hiq hne
  have hlen_sum : (S.toList.map (fun i => (I i).len)).sum ≤ 1 := by
    have hmap_len : ((S.toList.map (fun i => ((I i).a, (I i).len))).map Prod.snd) =
        S.toList.map (fun i => (I i).len) := by
      rw [List.map_map]; rfl
    rw [hmap_len] at hlen_sub
    linarith
  have hu_le : ((S.toList.map (fun i => (I i).len)).map u).sum ≤ 1 := by
    apply hu.2
    · intro x hx
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      exact ⟨le_of_lt (I i).hlen, by linarith [(I i).ha0, (I i).hab1]⟩
    · exact hlen_sum
  rw [List.map_map] at hu_le
  rw [finset_sum_eq_toList_map_sum]
  exact hu_le

/-- Core constructive 1D greedy peeling lemma on a fixed finite family of open intervals `I : Fin n → Intv1D`. -/
private lemma dff1d_frac_fin_le_maxLoad {n : ℕ} (I : Fin n → Intv1D)
    {u : ℝ → ℝ} (hu : IsDFF1D u)
    (pts : List ℝ) (hsort : pts.Pairwise (· < ·)) (hpts_len : 2 ≤ pts.length)
    (hpts0 : pts[0]'(by omega) = 0)
    (hmem_a : ∀ i : Fin n, (I i).a ∈ pts)
    (hmem_b : ∀ i : Fin n, (I i).a + (I i).len ∈ pts) :
    let m := pts.length - 1
    let cov : Fin n → Fin m → Prop := fun i k => segCovered pts (I i) k.1 (by omega)
    let load : (Fin n → ℝ) → Fin m → ℝ := fun w k =>
      ∑ i : Fin n, @ite ℝ (cov i k) (Classical.propDecidable _) (w i) 0
    ∀ (fuel : ℕ) (w : Fin n → ℝ) (L : ℝ),
      (∀ i, 0 ≤ w i) →
      (∀ k : Fin m, load w k ≤ L) →
      0 ≤ L →
      (Finset.univ.filter (fun i : Fin n => 0 < w i)).card +
      (Finset.univ.filter (fun k : Fin m => load w k < L)).card ≤ fuel →
      ∑ i : Fin n, w i * u (I i).len ≤ L := by
  classical
  intro m cov load
  have hm_pos : 0 < m := by dsimp [m]; omega
  have hcov_disj : ∀ i j : Fin n, ∀ k : Fin m,
      ((I i).a + (I i).len ≤ (I j).a ∨ (I j).a + (I j).len ≤ (I i).a) →
      ¬(cov i k ∧ cov j k) := by
    intro i j k hsep ⟨hci, hcj⟩
    have hlt : pts[k.1]'(by omega) < pts[k.1 + 1]'(by omega) :=
      List.pairwise_iff_getElem.mp hsort k.1 (k.1 + 1) (by omega) (by omega) (by omega)
    rcases hsep with h | h <;> linarith [hci.1, hci.2, hcj.1, hcj.2]
  have exists_chain : ∀ (w : Fin n → ℝ) (L : ℝ),
      (∀ i, 0 ≤ w i) → (∀ k : Fin m, load w k ≤ L) → 0 < L →
      ∀ (rem : ℕ) (start : ℕ) (hstart : start ≤ m), m - start ≤ rem →
      (start = 0 ∨ ∃ ip : Fin n, 0 < w ip ∧
        (∀ hk : start - 1 < m, cov ip ⟨start - 1, hk⟩) ∧
        (I ip).a + (I ip).len = pts[start]'(by omega)) →
      ∃ S : Finset (Fin n),
        (∀ i ∈ S, 0 < w i) ∧
        (∀ i ∈ S, pts[start]'(by omega) ≤ (I i).a) ∧
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → (I i).a + (I i).len ≤ (I j).a ∨ (I j).a + (I j).len ≤ (I i).a) ∧
        (∀ k : Fin m, start ≤ k.1 → load w k = L → ∃ i ∈ S, cov i k) := by
    intro w L hw hload hLpos rem
    induction rem with
    | zero =>
      intro start hstart hrem _
      refine ⟨∅, by simp, by simp, by simp, ?_⟩
      intro k hk _
      omega
    | succ rem ih =>
      intro start hstart hrem hprev
      by_cases hex : ∃ k : Fin m, start ≤ k.1 ∧ load w k = L
      · let tight := Finset.univ.filter (fun k : Fin m => start ≤ k.1 ∧ load w k = L)
        have ht_ne : tight.Nonempty := by
          rcases hex with ⟨k, hk1, hk2⟩
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1, hk2⟩⟩
        let k₀ : Fin m := tight.min' ht_ne
        have hk₀_mem : k₀ ∈ tight := Finset.min'_mem tight ht_ne
        have hk₀_ge : start ≤ k₀.1 := (Finset.mem_filter.mp hk₀_mem).2.1
        have hk₀_eq : load w k₀ = L := (Finset.mem_filter.mp hk₀_mem).2.2
        have hk₀_min : ∀ k : Fin m, start ≤ k.1 → load w k = L → k₀.1 ≤ k.1 := by
          intro k hk1 hk2
          exact Finset.min'_le tight k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1, hk2⟩)
        have hex_i0 : ∃ i₀ : Fin n, 0 < w i₀ ∧ cov i₀ k₀ ∧ pts[start]'(by omega) ≤ (I i₀).a := by
          by_contra hnone
          push Not at hnone
          rcases hprev with rfl | ⟨ip, hip_w, hip_cov, hip_end⟩
          · have hzero : load w k₀ = 0 := by
              apply Finset.sum_eq_zero
              intro i _
              split_ifs with hci
              · have hle0 : w i ≤ 0 := by
                  by_contra hpos
                  push Not at hpos
                  have := hnone i hpos hci
                  linarith [(I i).ha0, hpts0]
                linarith [hw i]
              · rfl
            linarith
          · have hst_pos : 0 < start := by
              by_contra h0
              have hst0 : start = 0 := by omega
              subst hst0
              linarith [(I ip).ha0, (I ip).hlen, hpts0, hip_end]
            let kp : Fin m := ⟨start - 1, by omega⟩
            have hip_cov_kp : cov ip kp := hip_cov (by omega)
            have hip_not_k0 : ¬ cov ip k₀ := by
              intro hck0
              have hlt : pts[k₀.1]'(by omega) < pts[k₀.1 + 1]'(by omega) :=
                List.pairwise_iff_getElem.mp hsort k₀.1 (k₀.1 + 1) (by omega) (by omega) (by omega)
              have hst_le_k0 : pts[start]'(by omega) ≤ pts[k₀.1]'(by omega) := by
                rcases lt_or_eq_of_le hk₀_ge with hlt' | heq'
                · exact le_of_lt (List.pairwise_iff_getElem.mp hsort start k₀.1 (by omega) (by omega) hlt')
                · simp [heq']
              linarith [hck0.2, hip_end, hlt, hst_le_k0]
            have hsub_cov : ∀ i : Fin n, 0 < w i → cov i k₀ → cov i kp := by
              intro i hwi hci
              have hlt_a : (I i).a < pts[start]'(by omega) := hnone i hwi hci
              have hkp_succ : kp.1 + 1 = start := by dsimp [kp]; omega
              have ha_le : (I i).a ≤ pts[kp.1]'(by omega) := by
                rcases sorted_lt_no_between hsort (k := kp.1) (by omega) (hmem_a i) with h | h
                · exact h
                · simp only [hkp_succ] at h; linarith
              have hst_le_b : pts[kp.1 + 1]'(by omega) ≤ (I i).a + (I i).len := by
                have hst_le_k0 : pts[start]'(by omega) ≤ pts[k₀.1 + 1]'(by omega) :=
                  le_of_lt (List.pairwise_iff_getElem.mp hsort start (k₀.1 + 1) (by omega) (by omega) (by omega))
                simp only [hkp_succ]
                linarith [hci.2]
              exact ⟨ha_le, hst_le_b⟩
            have hload_kp_ge : load w k₀ + w ip ≤ load w kp := by
              have hterm : ∀ i : Fin n,
                  (@ite ℝ (cov i k₀) (Classical.propDecidable _) (w i) 0) +
                  (if i = ip then w ip else 0) ≤
                  @ite ℝ (cov i kp) (Classical.propDecidable _) (w i) 0 := by
                intro i
                by_cases hi_eq : i = ip
                · subst hi_eq
                  rw [ite_true_of (rfl : i = i), ite_false_of hip_not_k0, ite_true_of hip_cov_kp]
                  linarith
                · rw [ite_false_of hi_eq, add_zero]
                  by_cases hci : cov i k₀
                  · rw [ite_true_of hci]
                    by_cases hwi : 0 < w i
                    · rw [ite_true_of (hsub_cov i hwi hci)]
                    · have hwi0 : w i = 0 := by linarith [hw i]
                      rw [hwi0]; split_ifs <;> linarith
                  · rw [ite_false_of hci]
                    split_ifs <;> linarith [hw i]
              have hsum_le := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
              rw [Finset.sum_add_distrib] at hsum_le
              have hsum_ip : (∑ i : Fin n, if i = ip then w ip else 0) = w ip := by simp
              rw [hsum_ip] at hsum_le
              exact hsum_le
            linarith [hload kp]
        rcases hex_i0 with ⟨i₀, hi₀_w, hi₀_cov, hi₀_ge⟩
        rcases List.getElem_of_mem (hmem_b i₀) with ⟨ns, hns_lt, hns_eq⟩
        have hns_le_m : ns ≤ m := by dsimp [m]; omega
        have hns_gt_k0 : k₀.1 + 1 ≤ ns := by
          by_contra hlt'
          push Not at hlt'
          have h1 : pts[ns] < pts[k₀.1 + 1]'(by omega) :=
            List.pairwise_iff_getElem.mp hsort ns (k₀.1 + 1) hns_lt (by omega) (by omega)
          linarith [hi₀_cov.2, hns_eq]
        have hi0_cov_prev : ∀ hk : ns - 1 < m, cov i₀ ⟨ns - 1, hk⟩ := by
          intro hk
          constructor
          · have hk0_le : k₀.1 ≤ ns - 1 := by omega
            have hle_pts : pts[k₀.1]'(by omega) ≤ pts[ns - 1]'(by omega) := by
              rcases lt_or_eq_of_le hk0_le with hlt | heq
              · exact le_of_lt (List.pairwise_iff_getElem.mp hsort k₀.1 (ns - 1) (by omega) (by omega) hlt)
              · simp [heq]
            linarith [hi₀_cov.1]
          · have heq_idx : ns - 1 + 1 = ns := by omega
            simp only [heq_idx, hns_eq]
            exact le_rfl
        have hrec := ih ns hns_le_m (by omega) (Or.inr ⟨i₀, hi₀_w, hi0_cov_prev, hns_eq.symm⟩)
        rcases hrec with ⟨S', hS'_w, hS'_ge, hS'_sep, hS'_cov⟩
        refine ⟨insert i₀ S', ?_, ?_, ?_, ?_⟩
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · exact hi₀_w
          · exact hS'_w i hi'
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · exact hi₀_ge
          · have hst_le_ns : pts[start]'(by omega) ≤ pts[ns]'(by omega) :=
              le_of_lt (List.pairwise_iff_getElem.mp hsort start ns (by omega) hns_lt (by omega))
            linarith [hS'_ge i hi']
        · intro i hi j hj hij
          rcases Finset.mem_insert.mp hi with rfl | hi' <;>
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · exact absurd rfl hij
          · left; linarith [hS'_ge j hj', hns_eq]
          · right; linarith [hS'_ge i hi', hns_eq]
          · exact hS'_sep i hi' j hj' hij
        · intro k hk_ge hk_eq
          by_cases hk_ns : ns ≤ k.1
          · rcases hS'_cov k hk_ns hk_eq with ⟨i, hi, hci⟩
            exact ⟨i, Finset.mem_insert_of_mem hi, hci⟩
          · refine ⟨i₀, Finset.mem_insert_self _ _, ?_⟩
            have hk0_le_k : k₀.1 ≤ k.1 := hk₀_min k hk_ge hk_eq
            have h1 : pts[k₀.1]'(by omega) ≤ pts[k.1]'(by omega) := by
              rcases lt_or_eq_of_le hk0_le_k with hlt | heq
              · exact le_of_lt (List.pairwise_iff_getElem.mp hsort k₀.1 k.1 (by omega) (by omega) hlt)
              · simp [heq]
            have h2 : pts[k.1 + 1]'(by omega) ≤ pts[ns] := by
              have hk1_le : k.1 + 1 ≤ ns := by omega
              rcases lt_or_eq_of_le hk1_le with hlt | heq
              · exact le_of_lt (List.pairwise_iff_getElem.mp hsort (k.1 + 1) ns (by omega) hns_lt hlt)
              · simp [heq]
            exact ⟨by linarith [hi₀_cov.1], by linarith [hns_eq]⟩
      · refine ⟨∅, by simp, by simp, by simp, ?_⟩
        intro k hk1 hk2
        exact absurd ⟨k, hk1, hk2⟩ hex
  intro fuel
  induction fuel with
  | zero =>
    intro w L hw _ hL hcard
    have hzero_w : ∀ i : Fin n, w i = 0 := by
      intro i
      by_contra hne
      have hpos : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm hne)
      have h1 : 1 ≤ (Finset.univ.filter (fun j : Fin n => 0 < w j)).card :=
        Finset.one_le_card.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩⟩
      omega
    have hsum0 : ∑ i : Fin n, w i * u (I i).len = 0 :=
      Finset.sum_eq_zero (fun i _ => by rw [hzero_w i, zero_mul])
    linarith
  | succ fuel ih =>
    intro w L hw hload hL hcard
    by_cases hL0 : L = 0
    · subst hL0
      have hzero_w : ∀ i : Fin n, w i = 0 := by
        intro i
        rcases List.getElem_of_mem (hmem_a i) with ⟨pa, hpa, hpa_eq⟩
        rcases List.getElem_of_mem (hmem_b i) with ⟨pb, hpb, hpb_eq⟩
        have hpab : pa < pb := by
          by_contra hge
          push Not at hge
          have hle : pts[pb] ≤ pts[pa] := by
            rcases lt_or_eq_of_le hge with hlt | heq
            · exact le_of_lt (List.pairwise_iff_getElem.mp hsort pb pa hpb hpa hlt)
            · simp [heq]
          linarith [(I i).hlen, hpa_eq, hpb_eq]
        let k : Fin m := ⟨pa, by dsimp [m]; omega⟩
        have hci : cov i k := by
          refine ⟨by simp [k, hpa_eq], ?_⟩
          have h1 : pts[pa + 1]'(by omega) ≤ pts[pb] := by
            have : pa + 1 ≤ pb := by omega
            rcases lt_or_eq_of_le this with hlt | heq
            · exact le_of_lt (List.pairwise_iff_getElem.mp hsort (pa + 1) pb (by omega) hpb hlt)
            · simp [heq]
          linarith [hpb_eq]
        have hle_load : w i ≤ load w k := by
          have hsingle := Finset.single_le_sum (s := Finset.univ)
            (f := fun j : Fin n => @ite ℝ (cov j k) (Classical.propDecidable _) (w j) 0)
            (fun j _ => by split_ifs <;> linarith [hw j])
            (Finset.mem_univ i)
          rw [ite_true_of hci] at hsingle
          exact hsingle
        linarith [hw i, hload k]
      have hsum0 : ∑ i : Fin n, w i * u (I i).len = 0 :=
        Finset.sum_eq_zero (fun i _ => by rw [hzero_w i, zero_mul])
      linarith
    · have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
      rcases exists_chain w L hw hload hLpos m 0 (by omega) (by omega) (Or.inl rfl) with
        ⟨S, hS_w, _, hS_sep, hS_cov⟩
      let U : Finset (Fin m) :=
        Finset.univ.filter (fun k : Fin m => load w k < L ∧ ∀ i ∈ S, ¬ cov i k)
      let cands : Finset ℝ := S.image w ∪ U.image (fun k => L - load w k)
      by_cases hc_ne : cands.Nonempty
      · let δ : ℝ := cands.min' hc_ne
        have hδ_mem : δ ∈ cands := Finset.min'_mem cands hc_ne
        have hδ_pos : 0 < δ := by
          rcases Finset.mem_union.mp hδ_mem with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨i, hi, heq⟩
            rw [← heq]; exact hS_w i hi
          · rcases Finset.mem_image.mp h2 with ⟨k, hk, heq⟩
            have hk_lt := (Finset.mem_filter.mp hk).2.1
            linarith
        have hδ_le_w : ∀ i ∈ S, δ ≤ w i := by
          intro i hi
          exact Finset.min'_le cands (w i) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
        have hδ_le_U : ∀ k ∈ U, δ ≤ L - load w k := by
          intro k hk
          exact Finset.min'_le cands (L - load w k) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk))
        have hδ_le_L : δ ≤ L := by
          rcases Finset.mem_union.mp hδ_mem with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨i, hi, heq⟩
            rcases List.getElem_of_mem (hmem_a i) with ⟨pa, hpa, hpa_eq⟩
            rcases List.getElem_of_mem (hmem_b i) with ⟨pb, hpb, hpb_eq⟩
            have hpab : pa < pb := by
              by_contra hge; push Not at hge
              have hle : pts[pb] ≤ pts[pa] := by
                rcases lt_or_eq_of_le hge with hlt | heq'
                · exact le_of_lt (List.pairwise_iff_getElem.mp hsort pb pa hpb hpa hlt)
                · simp [heq']
              linarith [(I i).hlen, hpa_eq, hpb_eq]
            let k : Fin m := ⟨pa, by dsimp [m]; omega⟩
            have hci : cov i k := by
              refine ⟨by simp [k, hpa_eq], ?_⟩
              have h1' : pts[pa + 1]'(by omega) ≤ pts[pb] := by
                have : pa + 1 ≤ pb := by omega
                rcases lt_or_eq_of_le this with hlt | heq'
                · exact le_of_lt (List.pairwise_iff_getElem.mp hsort (pa + 1) pb (by omega) hpb hlt)
                · simp [heq']
              linarith [hpb_eq]
            have hle_load : w i ≤ load w k := by
              have hs := Finset.single_le_sum (s := Finset.univ)
                (f := fun j : Fin n => @ite ℝ (cov j k) (Classical.propDecidable _) (w j) 0)
                (fun j _ => by split_ifs <;> linarith [hw j]) (Finset.mem_univ i)
              rw [ite_true_of hci] at hs; exact hs
            linarith [hload k, heq]
          · rcases Finset.mem_image.mp h2 with ⟨k, hk, heq⟩
            have hload_nn : 0 ≤ load w k :=
              Finset.sum_nonneg (fun i _ => by split_ifs <;> linarith [hw i])
            linarith
        let w' : Fin n → ℝ := fun i => if i ∈ S then w i - δ else w i
        have hw'_nn : ∀ i, 0 ≤ w' i := by
          intro i
          dsimp only [w']
          split_ifs with hi
          · linarith [hδ_le_w i hi]
          · exact hw i
        have hload_rel : ∀ k : Fin m,
            load w' k = if (∃ i ∈ S, cov i k) then load w k - δ else load w k := by
          intro k
          have hdiff : load w' k - load w k =
              -(∑ i : Fin n, if i ∈ S ∧ cov i k then δ else 0) := by
            have hsub : load w' k - load w k =
                ∑ i : Fin n, ((@ite ℝ (cov i k) (Classical.propDecidable _) (w' i) 0) -
                              (@ite ℝ (cov i k) (Classical.propDecidable _) (w i) 0)) := by
              simp only [load, Finset.sum_sub_distrib]
            rw [hsub, ← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro i _
            dsimp only [w']
            by_cases hi : i ∈ S <;> by_cases hc : cov i k <;> simp [hi, hc]
          split_ifs with hex
          · rcases hex with ⟨i₀, hi₀S, hi₀c⟩
            have huniq : (∑ i : Fin n, if i ∈ S ∧ cov i k then δ else 0) = δ := by
              rw [Finset.sum_eq_single i₀]
              · simp [hi₀S, hi₀c]
              · intro j _ hne
                split_ifs with hj
                · exfalso
                  exact hcov_disj i₀ j k (hS_sep i₀ hi₀S j hj.1 (Ne.symm hne)) ⟨hi₀c, hj.2⟩
                · rfl
              · intro h; exact absurd (Finset.mem_univ i₀) h
            linarith
          · have hzero : (∑ i : Fin n, if i ∈ S ∧ cov i k then δ else 0) = 0 := by
              apply Finset.sum_eq_zero
              intro i _
              split_ifs with hi
              · exact absurd ⟨i, hi.1, hi.2⟩ hex
              · rfl
            linarith
        have hload'_le : ∀ k : Fin m, load w' k ≤ L - δ := by
          intro k
          rw [hload_rel k]
          split_ifs with hex
          · linarith [hload k]
          · have hk_lt : load w k < L := by
              by_contra hge
              have heq : load w k = L := le_antisymm (hload k) (by linarith)
              exact hex (hS_cov k (Nat.zero_le _) heq)
            have hkU : k ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_lt, fun i hi hc => hex ⟨i, hi, hc⟩⟩
            linarith [hδ_le_U k hkU]
        have hsub_pos : Finset.univ.filter (fun i : Fin n => 0 < w' i) ⊆
            Finset.univ.filter (fun i : Fin n => 0 < w i) := by
          intro i hi
          have h1 := (Finset.mem_filter.mp hi).2
          apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _, ?_⟩
          dsimp only [w'] at h1
          split_ifs at h1 <;> linarith
        have hsub_lt : Finset.univ.filter (fun k : Fin m => load w' k < L - δ) ⊆
            Finset.univ.filter (fun k : Fin m => load w k < L) := by
          intro k hk
          have h1 := (Finset.mem_filter.mp hk).2
          rw [hload_rel k] at h1
          apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _, ?_⟩
          split_ifs at h1 with hex
          · linarith
          · by_contra hge
            have heq : load w k = L := le_antisymm (hload k) (by linarith)
            exact hex (hS_cov k (Nat.zero_le _) heq)
        have hcard_lt :
            (Finset.univ.filter (fun i : Fin n => 0 < w' i)).card +
            (Finset.univ.filter (fun k : Fin m => load w' k < L - δ)).card <
            (Finset.univ.filter (fun i : Fin n => 0 < w i)).card +
            (Finset.univ.filter (fun k : Fin m => load w k < L)).card := by
          have hc1 := Finset.card_le_card hsub_pos
          have hc2 := Finset.card_le_card hsub_lt
          rcases Finset.mem_union.mp hδ_mem with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨istar, histarS, histareq⟩
            have hss : Finset.univ.filter (fun i : Fin n => 0 < w' i) ⊂
                Finset.univ.filter (fun i : Fin n => 0 < w i) := by
              rw [Finset.ssubset_iff_of_subset hsub_pos]
              refine ⟨istar, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_w istar histarS⟩, ?_⟩
              intro hmem
              have hgt := (Finset.mem_filter.mp hmem).2
              dsimp only [w'] at hgt
              rw [ite_true_of histarS] at hgt
              linarith
            have hlt1 := Finset.card_lt_card hss
            omega
          · rcases Finset.mem_image.mp h2 with ⟨kstar, hkstarU, hkstareq⟩
            have hss : Finset.univ.filter (fun k : Fin m => load w' k < L - δ) ⊂
                Finset.univ.filter (fun k : Fin m => load w k < L) := by
              rw [Finset.ssubset_iff_of_subset hsub_lt]
              have hkstarf := Finset.mem_filter.mp hkstarU
              refine ⟨kstar, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkstarf.2.1⟩, ?_⟩
              intro hmem
              have hgt := (Finset.mem_filter.mp hmem).2
              rw [hload_rel kstar] at hgt
              have hnot : ¬ (∃ i ∈ S, cov i kstar) := by
                rintro ⟨i, hi, hc⟩; exact hkstarf.2.2 i hi hc
              rw [ite_false_of hnot] at hgt
              linarith
            have hlt2 := Finset.card_lt_card hss
            omega
        have hrec := ih w' (L - δ) hw'_nn hload'_le (by linarith) (by omega)
        have hS_u_le : ∑ i ∈ S, u (I i).len ≤ 1 := dff1d_sum_le_one_of_pairwise_sep I hu hS_sep
        have hsplit : ∑ i : Fin n, w i * u (I i).len =
            (∑ i : Fin n, w' i * u (I i).len) + δ * (∑ i ∈ S, u (I i).len) := by
          rw [Finset.mul_sum]
          have h1 : (∑ i : Fin n, w i * u (I i).len) - (∑ i : Fin n, w' i * u (I i).len) =
              ∑ i : Fin n, if i ∈ S then δ * u (I i).len else 0 := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro i _
            dsimp only [w']
            split_ifs <;> ring
          have h2 : (∑ i : Fin n, if i ∈ S then δ * u (I i).len else 0) =
              ∑ i ∈ S, δ * u (I i).len := by
            rw [← Finset.sum_filter]
            congr 1; ext i; simp
          linarith
        nlinarith
      · exfalso
        let k0 : Fin m := ⟨0, hm_pos⟩
        by_cases hlt : load w k0 < L
        · have hkU : k0 ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, fun i hi _ =>
            hc_ne ⟨w i, Finset.mem_union_left _ (Finset.mem_image_of_mem w hi)⟩⟩
          exact hc_ne ⟨L - load w k0, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hkU)⟩
        · have heq : load w k0 = L := le_antisymm (hload k0) (by linarith)
          rcases hS_cov k0 (Nat.zero_le _) heq with ⟨i, hi, _⟩
          exact hc_ne ⟨w i, Finset.mem_union_left _ (Finset.mem_image_of_mem w hi)⟩

private lemma ite_cl_true {P : Prop} (h : P) (a b : ℝ) :
    @ite ℝ P (Classical.propDecidable _) a b = a := by
  split_ifs; rfl

private lemma ite_cl_false {P : Prop} (h : ¬P) (a b : ℝ) :
    @ite ℝ P (Classical.propDecidable _) a b = b := by
  split_ifs; rfl

/-- List-level 1D fractional interval packing theorem for any 1D DFF `u`. -/
lemma dff1d_frac_interval_le_one {u : ℝ → ℝ} (hu : IsDFF1D u)
    (FP : List (ℝ × (ℝ × ℝ)))
    (hvalid : ∀ e ∈ FP, 0 ≤ e.1 ∧ 0 < e.2.2 ∧ 0 ≤ e.2.1 ∧ e.2.1 + e.2.2 ≤ 1)
    (hload : ∀ t : ℝ, (FP.map (fun e =>
      @ite ℝ (e.2.1 < t ∧ t < e.2.1 + e.2.2) (Classical.propDecidable _) e.1 0)).sum ≤ 1) :
    (FP.map (fun e => e.1 * u e.2.2)).sum ≤ 1 := by
  classical
  let n := FP.length
  let I : Fin n → Intv1D := fun i =>
    let e := FP[i.1]'i.2
    let he := hvalid e (List.getElem_mem i.2)
    ⟨e.2.1, e.2.2, he.2.1, he.2.2.1, he.2.2.2⟩
  let w : Fin n → ℝ := fun i => (FP[i.1]'i.2).1
  let E : Finset ℝ :=
    ({0, 1} : Finset ℝ) ∪ Finset.univ.image (fun i : Fin n => (I i).a) ∪
    Finset.univ.image (fun i : Fin n => (I i).a + (I i).len)
  let pts : List ℝ := E.sort (· ≤ ·)
  have hsort_le : pts.Pairwise (· ≤ ·) := E.pairwise_sort (· ≤ ·)
  have hnodup : pts.Nodup := E.sort_nodup (· ≤ ·)
  have hsort : pts.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro p q hp hq hpq
    have hle := List.pairwise_iff_getElem.mp hsort_le p q hp hq hpq
    have hne : pts[p] ≠ pts[q] := by
      intro heq
      exact absurd (List.Nodup.getElem_inj_iff hnodup |>.mp heq) (Nat.ne_of_lt hpq)
    exact lt_of_le_of_ne hle hne
  have hmem_E : ∀ x, x ∈ pts ↔ x ∈ E := fun x => E.mem_sort (· ≤ ·)
  have h0_mem : (0 : ℝ) ∈ pts := (hmem_E 0).mpr (by simp [E])
  have h1_mem : (1 : ℝ) ∈ pts := (hmem_E 1).mpr (by simp [E])
  have hpts_len : 2 ≤ pts.length := by
    rcases List.getElem_of_mem h0_mem with ⟨p0, hp0, hp0_eq⟩
    rcases List.getElem_of_mem h1_mem with ⟨p1, hp1, hp1_eq⟩
    have hne : p0 ≠ p1 := by intro h; subst h; linarith
    omega
  have hpts_nonneg : ∀ x ∈ pts, 0 ≤ x := by
    intro x hx
    have hxE := (hmem_E x).mp hx
    simp only [E, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hxE
    rcases hxE with ((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact le_rfl
    · norm_num
    · exact (I i).ha0
    · linarith [(I i).ha0, (I i).hlen]
  have hpts0 : pts[0]'(by omega) = 0 := by
    have h0lt : 0 < pts.length := by omega
    have hge0 : (0 : ℝ) ≤ pts[0]'h0lt := hpts_nonneg _ (List.getElem_mem h0lt)
    rcases List.getElem_of_mem h0_mem with ⟨p0, hp0, hp0_eq⟩
    have hle0 : pts[0]'(by omega) ≤ pts[p0]'hp0 := by
      rcases Nat.eq_zero_or_pos p0 with rfl | hpos
      · exact le_rfl
      · exact le_of_lt (List.pairwise_iff_getElem.mp hsort 0 p0 (by omega) hp0 hpos)
    linarith
  have hmem_a : ∀ i : Fin n, (I i).a ∈ pts := fun i =>
    (hmem_E _).mpr (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have hmem_b : ∀ i : Fin n, (I i).a + (I i).len ∈ pts := fun i =>
    (hmem_E _).mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hbound := dff1d_frac_fin_le_maxLoad I hu pts hsort hpts_len hpts0 hmem_a hmem_b
    (n + (pts.length - 1)) w 1
    (fun i => (hvalid _ (List.getElem_mem i.2)).1)
    (by
      intro k
      have hk1 : k.1 + 1 < pts.length := by have := k.2; omega
      let mid := (pts[k.1]'(by omega) + pts[k.1 + 1]'hk1) / 2
      have hconv : (∑ i : Fin n, @ite ℝ (segCovered pts (I i) k.1 hk1) (Classical.propDecidable _) (w i) 0) =
          (FP.map (fun e => @ite ℝ (e.2.1 < mid ∧ mid < e.2.1 + e.2.2) (Classical.propDecidable _) e.1 0)).sum := by
        rw [← fin_sum_eq_list_map_sum FP]
        apply Finset.sum_congr rfl
        intro i _
        have hiff := in_open_mid_iff_segCovered hsort (I i) (hmem_a i) (hmem_b i) hk1
        by_cases h : segCovered pts (I i) k.1 hk1
        · have h' : (FP[i.1]'i.2).2.1 < mid ∧ mid < (FP[i.1]'i.2).2.1 + (FP[i.1]'i.2).2.2 := hiff.mpr h
          rw [ite_cl_true h, ite_cl_true h']
        · have h' : ¬ ((FP[i.1]'i.2).2.1 < mid ∧ mid < (FP[i.1]'i.2).2.1 + (FP[i.1]'i.2).2.2) := fun hm => h (hiff.mp hm)
          rw [ite_cl_false h, ite_cl_false h']
      dsimp only
      rw [hconv]
      exact hload mid)
    (by norm_num)
    (by
      have h1 : (Finset.univ.filter (fun i : Fin n => 0 < w i)).card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => 0 < w i)
      have h2 : (Finset.univ.filter (fun k : Fin (pts.length - 1) =>
          (∑ i : Fin n, @ite ℝ (segCovered pts (I i) k.1 (by have := k.2; omega)) (Classical.propDecidable _) (w i) 0) < 1)).card ≤
          pts.length - 1 := by
        simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin (pts.length - 1))) _
      exact Nat.add_le_add h1 h2)
  have heq_goal : (∑ i : Fin n, w i * u (I i).len) = (FP.map (fun e => e.1 * u e.2.2)).sum :=
    fin_sum_eq_list_map_sum FP (fun e => e.1 * u e.2.2)
  linarith

/-! ### Part 2: Coordinate-Wise Disintegration (`prodDFF` and `conv(Sep₁D)` are `CubeMeasure`-Induced) -/

/-- Every guarded separable 1D-product DFF `u₁(w) · u₂(h) · u₃(d)` induces a `CubeMeasure`
via three consecutive applications of `dff1d_frac_interval_le_one` along `x`, `y`, `z`. -/
def CubeMeasure.ofProdDFF {u₁ u₂ u₃ : ℝ → ℝ}
    (hu₁ : IsDFF1D u₁) (hu₂ : IsDFF1D u₂) (hu₃ : IsDFF1D u₃) : CubeMeasure where
  measureBox := fun p => prodDFF (u₁, u₂, u₃) p.box
  hnonneg := fun p => by
    unfold prodDFF
    split_ifs with h
    · exact mul_nonneg (mul_nonneg (hu₁.1 _ h.1 h.2.1) (hu₂.1 _ h.2.2.1 h.2.2.2.1))
        (hu₃.1 _ h.2.2.2.2.1 h.2.2.2.2.2)
    · exact le_rfl
  hfrac := by
    intro FP hvalid hpt
    -- Step 1: For every `(y, z)`, integrate out `x` using `u₁`
    have hstep1 : ∀ y z : ℝ,
        (FP.map (fun wp =>
          @ite ℝ ((wp.2.y < y ∧ y < wp.2.y + wp.2.box.h) ∧ (wp.2.z < z ∧ z < wp.2.z + wp.2.box.d))
            (Classical.propDecidable _) (wp.1 * u₁ wp.2.box.w) 0)).sum ≤ 1 := by
      intro y z
      let FPx := FP.map (fun wp =>
        (@ite ℝ ((wp.2.y < y ∧ y < wp.2.y + wp.2.box.h) ∧ (wp.2.z < z ∧ z < wp.2.z + wp.2.box.d))
          (Classical.propDecidable _) wp.1 0, (wp.2.x, wp.2.box.w)))
      have hx_le := dff1d_frac_interval_le_one hu₁ FPx
        (by
          intro e he
          rcases List.mem_map.mp he with ⟨wp, hwp, rfl⟩
          have hv := hvalid wp hwp
          refine ⟨by split_ifs <;> linarith [hv.1], hv.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.2.2.1⟩)
        (by
          intro x
          have heq : (FPx.map (fun e => @ite ℝ (e.2.1 < x ∧ x < e.2.1 + e.2.2) (Classical.propDecidable _) e.1 0)).sum =
              (FP.map (fun wp => @ite ℝ (InOpenBox wp.2 (x, y, z)) (Classical.propDecidable _) wp.1 0)).sum := by
            simp only [FPx, List.map_map]
            congr 1; apply List.map_congr_left
            intro wp _
            simp only [Function.comp_apply]
            by_cases hx : wp.2.x < x ∧ x < wp.2.x + wp.2.box.w <;>
            by_cases hy : wp.2.y < y ∧ y < wp.2.y + wp.2.box.h <;>
            by_cases hz : wp.2.z < z ∧ z < wp.2.z + wp.2.box.d <;>
            simp [InOpenBox, hx, hy, hz]
          rw [heq]; exact hpt (x, y, z))
      have heq_out : (FPx.map (fun e => e.1 * u₁ e.2.2)).sum =
          (FP.map (fun wp =>
            @ite ℝ ((wp.2.y < y ∧ y < wp.2.y + wp.2.box.h) ∧ (wp.2.z < z ∧ z < wp.2.z + wp.2.box.d))
              (Classical.propDecidable _) (wp.1 * u₁ wp.2.box.w) 0)).sum := by
        simp only [FPx, List.map_map]
        congr 1; apply List.map_congr_left
        intro wp _
        simp only [Function.comp_apply]
        split_ifs <;> ring
      linarith
    -- Step 2: For every `z`, integrate out `y` using `u₂`
    have hstep2 : ∀ z : ℝ,
        (FP.map (fun wp =>
          @ite ℝ (wp.2.z < z ∧ z < wp.2.z + wp.2.box.d)
            (Classical.propDecidable _) (wp.1 * u₁ wp.2.box.w * u₂ wp.2.box.h) 0)).sum ≤ 1 := by
      intro z
      let FPy := FP.map (fun wp =>
        (@ite ℝ (wp.2.z < z ∧ z < wp.2.z + wp.2.box.d)
          (Classical.propDecidable _) (wp.1 * u₁ wp.2.box.w) 0, (wp.2.y, wp.2.box.h)))
      have hy_le := dff1d_frac_interval_le_one hu₂ FPy
        (by
          intro e he
          rcases List.mem_map.mp he with ⟨wp, hwp, rfl⟩
          have hv := hvalid wp hwp
          have hu1_nn : 0 ≤ u₁ wp.2.box.w :=
            hu₁.1 _ (le_of_lt hv.2.1) (by linarith [hv.2.2.2.2.1, hv.2.2.2.2.2.2.2.1])
          refine ⟨by split_ifs <;> first | exact mul_nonneg hv.1 hu1_nn | exact le_rfl,
            hv.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1⟩)
        (by
          intro y
          have heq : (FPy.map (fun e => @ite ℝ (e.2.1 < y ∧ y < e.2.1 + e.2.2) (Classical.propDecidable _) e.1 0)).sum =
              (FP.map (fun wp =>
                @ite ℝ ((wp.2.y < y ∧ y < wp.2.y + wp.2.box.h) ∧ (wp.2.z < z ∧ z < wp.2.z + wp.2.box.d))
                  (Classical.propDecidable _) (wp.1 * u₁ wp.2.box.w) 0)).sum := by
            simp only [FPy, List.map_map]
            congr 1; apply List.map_congr_left
            intro wp _
            simp only [Function.comp_apply]
            split_ifs with h1 h2 h3 h4 h5
            all_goals first | rfl | (exfalso; tauto)
          rw [heq]; exact hstep1 y z)
      have heq_out : (FPy.map (fun e => e.1 * u₂ e.2.2)).sum =
          (FP.map (fun wp =>
            @ite ℝ (wp.2.z < z ∧ z < wp.2.z + wp.2.box.d)
              (Classical.propDecidable _) (wp.1 * u₁ wp.2.box.w * u₂ wp.2.box.h) 0)).sum := by
        simp only [FPy, List.map_map]
        congr 1; apply List.map_congr_left
        intro wp _
        simp only [Function.comp_apply]
        split_ifs <;> ring
      linarith
    -- Step 3: Integrate out `z` using `u₃`
    let FPz := FP.map (fun wp => (wp.1 * u₁ wp.2.box.w * u₂ wp.2.box.h, (wp.2.z, wp.2.box.d)))
    have hz_le := dff1d_frac_interval_le_one hu₃ FPz
      (by
        intro e he
        rcases List.mem_map.mp he with ⟨wp, hwp, rfl⟩
        have hv := hvalid wp hwp
        have hu1_nn : 0 ≤ u₁ wp.2.box.w :=
          hu₁.1 _ (le_of_lt hv.2.1) (by linarith [hv.2.2.2.2.1, hv.2.2.2.2.2.2.2.1])
        have hu2_nn : 0 ≤ u₂ wp.2.box.h :=
          hu₂.1 _ (le_of_lt hv.2.2.1) (by linarith [hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1])
        refine ⟨mul_nonneg (mul_nonneg hv.1 hu1_nn) hu2_nn,
          hv.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2⟩)
      (by
        intro z
        have heq : (FPz.map (fun e => @ite ℝ (e.2.1 < z ∧ z < e.2.1 + e.2.2) (Classical.propDecidable _) e.1 0)).sum =
            (FP.map (fun wp =>
              @ite ℝ (wp.2.z < z ∧ z < wp.2.z + wp.2.box.d)
                (Classical.propDecidable _) (wp.1 * u₁ wp.2.box.w * u₂ wp.2.box.h) 0)).sum := by
          simp only [FPz, List.map_map]
          rfl
        rw [heq]; exact hstep2 z)
    have heq_final : (FPz.map (fun e => e.1 * u₃ e.2.2)).sum =
        (FP.map (fun wp => wp.1 * prodDFF (u₁, u₂, u₃) wp.2.box)).sum := by
      simp only [FPz, List.map_map]
      congr 1; apply List.map_congr_left
      intro wp hwp
      have hv := hvalid wp hwp
      simp only [Function.comp_apply, prodDFF]
      rw [ite_true_of ⟨le_of_lt hv.2.1, by linarith [hv.2.2.2.2.1, hv.2.2.2.2.2.2.2.1],
        le_of_lt hv.2.2.1, by linarith [hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1],
        le_of_lt hv.2.2.2.1, by linarith [hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2]⟩]
      ring
    linarith

/-- Helper: swap summation order for a convex combination of `prodDFF`s over a fractional packing. -/
private lemma list_sum_convCombSep_frac
    (C : List (ℝ × ((ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)))) (FP : List (ℝ × Placed)) :
    (FP.map (fun wp => wp.1 * evalConvCombSep C wp.2.box)).sum =
    (C.map (fun c => c.1 * (FP.map (fun wp => wp.1 * prodDFF c.2 wp.2.box)).sum)).sum := by
  induction FP with
  | nil =>
    simp only [List.map_nil, List.sum_nil, mul_zero]
    induction C with
    | nil => simp
    | cons c cs ih => simp only [List.map_cons, List.sum_cons, zero_add]; exact ih
  | cons wp rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction C with
    | nil => simp [evalConvCombSep]
    | cons c cs ihC =>
      simp only [evalConvCombSep, List.map_cons, List.sum_cons] at ihC ⊢
      linarith

/-- **Tier 1 ⊆ Tier 2:** Every finite convex combination of guarded separable 1D-product DFFs
is measure-induced by an explicit `CubeMeasure`. -/
theorem convCombSep_measureInduced {C : List (ℝ × ((ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)))}
    (hC : IsConvCombSep C) :
    ∃ M : CubeMeasure, IsMeasureInducedBy (evalConvCombSep C) M := by
  have hnn : ∀ b : Box, 0 ≤ evalConvCombSep C b := by
    intro b
    unfold evalConvCombSep
    apply List.sum_nonneg
    intro x hx
    rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
    have hc' := hC.1 c hc
    have hp : 0 ≤ prodDFF c.2 b := by
      unfold prodDFF
      split_ifs with hb
      · exact mul_nonneg (mul_nonneg (hc'.2.1.1 _ hb.1 hb.2.1) (hc'.2.2.1.1 _ hb.2.2.1 hb.2.2.2.1))
          (hc'.2.2.2.1 _ hb.2.2.2.2.1 hb.2.2.2.2.2)
      · exact le_rfl
    exact mul_nonneg hc'.1 hp
  refine ⟨{
    measureBox := fun p => evalConvCombSep C p.box
    hnonneg := fun p => hnn p.box
    hfrac := by
      intro FP hvalid hpt
      rw [list_sum_convCombSep_frac]
      have hterm : ∀ c ∈ C, c.1 * (FP.map (fun wp => wp.1 * prodDFF c.2 wp.2.box)).sum ≤ c.1 * 1 := by
        intro c hc
        have hc' := hC.1 c hc
        have hM := (CubeMeasure.ofProdDFF hc'.2.1 hc'.2.2.1 hc'.2.2.2).hfrac FP hvalid hpt
        exact mul_le_mul_of_nonneg_left hM hc'.1
      have hle := sum_map_le_sum_map C
        (fun c => c.1 * (FP.map (fun wp => wp.1 * prodDFF c.2 wp.2.box)).sum)
        (fun c => c.1 * 1) hterm
      have h1 : (C.map (fun c => c.1 * 1)).sum = (C.map Prod.fst).sum := by
        congr 1; apply List.map_congr_left; intro c _; ring
      linarith [hC.2]
  }, ⟨hnn, fun _ _ => le_rfl⟩⟩

end NonSep3DDFF
