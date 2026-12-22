/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under Apache-2.0 license.
-/
module

public import NonSep3DDFF.Defs
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Superadditive Continuous-to-Discrete Reduction for 3D Orthogonal Packing

Proves that any superadditive rounding `φ : ℝ → ℕ` with `φ(1) = N` transfers any valid
continuous packing in `[0, 1]^3` to an integer-grid packing in `{0, …, N}^3`.
Instantiates both floor rounding (`N = M`) and strict-threshold ceiling rounding
`φ_M(w) = max(0, ⌈M·w⌉ - 1)` (`N = M - 1`), which preserves strict thresholds `w > k/M`.
-/

@[expose] public section

namespace NonSep3DDFF

/-- Superadditivity on `[0, 1]` with `φ(1) = N` (implies monotonicity on `[0, 1]`). -/
def IsSuperaddRounding (φ : ℝ → ℕ) (N : ℕ) : Prop :=
  φ 1 = N ∧
  (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ 1 → φ a + φ b ≤ φ (a + b)) ∧
  (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → φ a ≤ φ b)

/-- Any superadditive rounding transfers continuous packings in `[0, 1]^3` to integer-grid packings in `[0, N]^3`. -/
theorem transfer_valid_packing {φ : ℝ → ℕ} {N : ℕ} (hφ : IsSuperaddRounding φ N)
    {P : List Placed} (hP : ValidPacking P) :
    ValidIntPacking N (P.map (roundPlaced φ)) := by
  rcases hφ with ⟨h1, hadd, hmono⟩
  constructor
  · intro ip hip
    rcases List.mem_map.mp hip with ⟨p, hp, rfl⟩
    have hb := hP.1 p hp
    refine ⟨?_, ?_, ?_⟩
    · calc φ p.x + φ p.box.w ≤ φ (p.x + p.box.w) := hadd _ _ hb.2.2.2.1 (le_of_lt hb.1) hb.2.2.2.2.2.2.1
        _ ≤ φ 1 := hmono _ _ (by linarith [hb.1, hb.2.2.2.1]) hb.2.2.2.2.2.2.1 le_rfl
        _ = N := h1
    · calc φ p.y + φ p.box.h ≤ φ (p.y + p.box.h) := hadd _ _ hb.2.2.2.2.1 (le_of_lt hb.2.1) hb.2.2.2.2.2.2.2.1
        _ ≤ φ 1 := hmono _ _ (by linarith [hb.2.1, hb.2.2.2.2.1]) hb.2.2.2.2.2.2.2.1 le_rfl
        _ = N := h1
    · calc φ p.z + φ p.box.d ≤ φ (p.z + p.box.d) := hadd _ _ hb.2.2.2.2.2.1 (le_of_lt hb.2.2.1) hb.2.2.2.2.2.2.2.2
        _ ≤ φ 1 := hmono _ _ (by linarith [hb.2.2.1, hb.2.2.2.2.2.1]) hb.2.2.2.2.2.2.2.2 le_rfl
        _ = N := h1
  · rw [List.pairwise_map]
    have hsub : P.Pairwise (fun p q => p.InBin ∧ q.InBin ∧ Sep p q) := by
      have hin := hP.1
      have hpw := hP.2
      clear hP
      induction P with
      | nil => simp
      | cons a t ih =>
        rw [List.pairwise_cons] at hpw ⊢
        refine ⟨?_, ih (fun p hp => hin p (by simp [hp])) hpw.2⟩
        intro b hb
        exact ⟨hin a (by simp), hin b (by simp [hb]), hpw.1 b hb⟩
    refine hsub.imp ?_
    intro p q ⟨hp, hq, hsep⟩
    have step : ∀ a w b : ℝ, 0 ≤ a → 0 < w → 0 ≤ b → b ≤ 1 → a + w ≤ b →
        φ a + φ w ≤ φ b := by
      intro a w b ha hw _ hb1 hab
      calc φ a + φ w ≤ φ (a + w) := hadd _ _ ha (le_of_lt hw) (by linarith)
        _ ≤ φ b := hmono _ _ (by linarith) hab hb1
    rcases hsep with h | h | h | h | h | h
    · left; exact step _ _ _ hp.2.2.2.1 hp.1 hq.2.2.2.1 (by linarith [hq.1, hq.2.2.2.2.2.2.1]) h
    · right; left; exact step _ _ _ hq.2.2.2.1 hq.1 hp.2.2.2.1 (by linarith [hp.1, hp.2.2.2.2.2.2.1]) h
    · right; right; left; exact step _ _ _ hp.2.2.2.2.1 hp.2.1 hq.2.2.2.2.1 (by linarith [hq.2.1, hq.2.2.2.2.2.2.2.1]) h
    · right; right; right; left; exact step _ _ _ hq.2.2.2.2.1 hq.2.1 hp.2.2.2.2.1 (by linarith [hp.2.1, hp.2.2.2.2.2.2.2.1]) h
    · right; right; right; right; left; exact step _ _ _ hp.2.2.2.2.2.1 hp.2.2.1 hq.2.2.2.2.2.1 (by linarith [hq.2.2.1, hq.2.2.2.2.2.2.2.2]) h
    · right; right; right; right; right; exact step _ _ _ hq.2.2.2.2.2.1 hq.2.2.1 hp.2.2.2.2.2.1 (by linarith [hp.2.2.1, hp.2.2.2.2.2.2.2.2]) h

lemma phiStrict_isSuperaddRounding {M : ℕ} (hM : 1 ≤ M) :
    IsSuperaddRounding (phiStrict M) (M - 1) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  refine ⟨?_, ?_, ?_⟩
  · unfold phiStrict
    rw [mul_one]
    have hceil : ⌈(M : ℝ)⌉ = (M : ℤ) := Int.ceil_natCast M
    rw [hceil]
    omega
  · intro a b ha hb _
    unfold phiStrict
    by_cases ha0 : a = 0
    · subst ha0
      simp only [mul_zero, zero_add, Int.ceil_zero]
      have h0 : Int.toNat (-1 : ℤ) = 0 := rfl
      omega
    · by_cases hb0 : b = 0
      · subst hb0
        simp only [mul_zero, add_zero, Int.ceil_zero]
        have h0 : Int.toNat (-1 : ℤ) = 0 := rfl
        omega
      · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        have hca : (1 : ℤ) ≤ ⌈(M : ℝ) * a⌉ := by
          have : (0 : ℝ) < (M : ℝ) * a := mul_pos hMpos hapos
          have hlt : (0 : ℤ) < ⌈(M : ℝ) * a⌉ := Int.ceil_pos.mpr this
          omega
        have hcb : (1 : ℤ) ≤ ⌈(M : ℝ) * b⌉ := by
          have : (0 : ℝ) < (M : ℝ) * b := mul_pos hMpos hbpos
          have hlt : (0 : ℤ) < ⌈(M : ℝ) * b⌉ := Int.ceil_pos.mpr this
          omega
        have hcab : (1 : ℤ) ≤ ⌈(M : ℝ) * (a + b)⌉ := by
          have : (0 : ℝ) < (M : ℝ) * (a + b) := mul_pos hMpos (by linarith)
          have hlt : (0 : ℤ) < ⌈(M : ℝ) * (a + b)⌉ := Int.ceil_pos.mpr this
          omega
        have h1 : (⌈(M : ℝ) * a⌉ : ℝ) < (M : ℝ) * a + 1 := Int.ceil_lt_add_one _
        have h2 : (⌈(M : ℝ) * b⌉ : ℝ) < (M : ℝ) * b + 1 := Int.ceil_lt_add_one _
        have h3 : (M : ℝ) * (a + b) ≤ (⌈(M : ℝ) * (a + b)⌉ : ℝ) := Int.le_ceil _
        have hsum_real : ((⌈(M : ℝ) * a⌉ + ⌈(M : ℝ) * b⌉ : ℤ) : ℝ) <
            ((⌈(M : ℝ) * (a + b)⌉ + 2 : ℤ) : ℝ) := by
          push_cast
          linarith
        have hsum_int : ⌈(M : ℝ) * a⌉ + ⌈(M : ℝ) * b⌉ < ⌈(M : ℝ) * (a + b)⌉ + 2 := by
          exact_mod_cast hsum_real
        omega
  · intro a b _ hab _
    unfold phiStrict
    have hmul : (M : ℝ) * a ≤ (M : ℝ) * b := mul_le_mul_of_nonneg_left hab (le_of_lt hMpos)
    have hceil : ⌈(M : ℝ) * a⌉ ≤ ⌈(M : ℝ) * b⌉ := Int.ceil_mono hmul
    omega

/-- Floor discretization `⌊M · w⌋` is also superadditive on `[0, 1]` with `N = M`. -/
noncomputable def phiFloor (M : ℕ) (w : ℝ) : ℕ :=
  Nat.floor ((M : ℝ) * w)

lemma phiFloor_isSuperaddRounding (M : ℕ) :
    IsSuperaddRounding (phiFloor M) M := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phiFloor
    rw [mul_one]
    exact Nat.floor_natCast M
  · intro a b ha hb _
    unfold phiFloor
    rw [mul_add]
    have h1 : (Nat.floor ((M : ℝ) * a) : ℝ) ≤ (M : ℝ) * a :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) ha)
    have h2 : (Nat.floor ((M : ℝ) * b) : ℝ) ≤ (M : ℝ) * b :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) hb)
    exact Nat.le_floor (by push_cast; linarith)
  · intro a b _ hab _
    unfold phiFloor
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg M))

end NonSep3DDFF
