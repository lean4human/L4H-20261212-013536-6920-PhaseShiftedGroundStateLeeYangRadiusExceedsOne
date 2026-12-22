import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

open Filter
open scoped Topology

namespace LeeYang6920

/-- Telescoping estimate for powers in a ring with submultiplicative norm. -/
theorem norm_pow_succ_sub_pow_succ_le {A : Type*} [NormedRing A]
    (a b : A) {M : ℝ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (n : ℕ) :
    ‖a ^ (n + 1) - b ^ (n + 1)‖ ≤ ((n : ℝ) + 1) * M ^ n * ‖a - b‖ := by
  have hM := (norm_nonneg a).trans ha
  induction n with
  | zero => simp
  | succ n ih =>
      have hsplit :
          a ^ (n + 1 + 1) - b ^ (n + 1 + 1) =
            (a ^ (n + 1) - b ^ (n + 1)) * a + b ^ (n + 1) * (a - b) := by
        simp only [pow_succ a (n + 1), pow_succ b (n + 1), sub_mul, mul_sub]
        abel
      have hp : ‖b ^ (n + 1)‖ ≤ M ^ (n + 1) :=
        (norm_pow_le' b (Nat.succ_pos n)).trans (pow_le_pow_left₀ (norm_nonneg b) hb _)
      rw [hsplit]
      calc
        _ ≤ ‖(a ^ (n + 1) - b ^ (n + 1)) * a‖ + ‖b ^ (n + 1) * (a - b)‖ :=
          norm_add_le _ _
        _ ≤ ‖a ^ (n + 1) - b ^ (n + 1)‖ * ‖a‖ + ‖b ^ (n + 1)‖ * ‖a - b‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ (((n : ℝ) + 1) * M ^ n * ‖a - b‖) * M + M ^ (n + 1) * ‖a - b‖ :=
          add_le_add
            ((mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans
              (mul_le_mul_of_nonneg_right ih hM))
            (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
        _ = _ := by rw [Nat.cast_succ, pow_succ]; ring

private theorem eventually_norm_le_of_hasDerivAt_one {A : Type*} [NormedRing A]
    [NormOneClass A] [NormedAlgebra ℝ A] {F : ℝ → A} {X : A}
    (hzero : F 0 = 1) (hderiv : HasDerivAt F X 0) :
    ∀ᶠ t : ℝ in 𝓝 0, ‖F t‖ ≤ 1 + (‖X‖ + 1) * ‖t‖ := by
  have hlittle := (hasDerivAt_iff_isLittleO_nhds_zero.mp hderiv).def
    (show (0 : ℝ) < 1 from zero_lt_one)
  filter_upwards [hlittle] with t ht
  have hrem : ‖F t - 1 - t • X‖ ≤ ‖t‖ := by
    simpa only [zero_add, hzero, one_mul] using ht
  calc
    ‖F t‖ = ‖(F t - 1 - t • X) + (1 + t • X)‖ := by
      congr 1
      abel
    _ ≤ ‖F t - 1 - t • X‖ + ‖(1 : A) + t • X‖ := norm_add_le _ _
    _ ≤ ‖t‖ + (‖(1 : A)‖ + ‖t • X‖) := add_le_add hrem (norm_add_le _ _)
    _ = _ := by rw [norm_one, norm_smul]; ring

/-- The Euler product limit only needs the first derivative of one step at zero. -/
theorem tendsto_euler_pow_of_hasDerivAt {A : Type*} [NormedRing A] [NormOneClass A]
    [NormedAlgebra ℝ A] [CompleteSpace A] {F : ℝ → A} {X : A}
    (hzero : F 0 = 1) (hderiv : HasDerivAt F X 0) (T : ℝ) :
    Tendsto (fun m : ℕ => F (T / ((m + 1 : ℕ) : ℝ)) ^ (m + 1)) atTop
      (𝓝 (NormedSpace.exp (T • X))) := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  let E : ℝ → A := fun t => NormedSpace.exp (t • X)
  let C : ℝ := ‖X‖ + 1
  let step : ℕ → ℝ := fun m => T / ((m + 1 : ℕ) : ℝ)
  have hE0 : E 0 = 1 := by simp only [E, zero_smul, NormedSpace.exp_zero]
  have hEderiv : HasDerivAt E X 0 := by
    simpa only [E, zero_smul, NormedSpace.exp_zero, one_mul] using hasDerivAt_exp_smul_const X (0 : ℝ)
  have hstep : Tendsto step atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat T).comp (tendsto_add_atTop_nat 1)
  have hFbound : ∀ᶠ m in atTop, ‖F (step m)‖ ≤ 1 + C * ‖step m‖ :=
    hstep.eventually (eventually_norm_le_of_hasDerivAt_one hzero hderiv)
  have hEbound : ∀ᶠ m in atTop, ‖E (step m)‖ ≤ 1 + C * ‖step m‖ :=
    hstep.eventually (eventually_norm_le_of_hasDerivAt_one hE0 hEderiv)
  have hlinear : HasDerivAt (F - E) (X - X) 0 := hderiv.sub hEderiv
  have hsmall (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ m in atTop, ‖F (step m) - E (step m)‖ ≤ δ * ‖step m‖ := by
    have he := (hasDerivAt_iff_isLittleO_nhds_zero.mp hlinear).def hδ
    exact hstep.eventually (by
      simpa only [zero_add, Pi.sub_apply, hzero, hE0, sub_self, smul_zero, sub_zero] using he)
  have hnorm_step (m : ℕ) : ‖step m‖ * (↑(m + 1 : ℕ) : ℝ) = ‖T‖ := by
    have hm : 0 < (↑(m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    dsimp [step]
    simp only [abs_div, abs_of_pos hm, div_mul_cancel₀ _ hm.ne']
  have hexact (m : ℕ) : E (step m) ^ (m + 1) = NormedSpace.exp (T • X) := by
    have hm : 0 < (↑(m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    dsimp [E, step]
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_comm (↑(m + 1 : ℕ) : ℝ), div_mul_cancel₀ _ hm.ne']
  have hgrowth (m : ℕ) : (1 + C * ‖step m‖) ^ m ≤ Real.exp (C * ‖T‖) := by
    have hC : 0 ≤ C := add_nonneg (norm_nonneg _) zero_le_one
    have hterm : 0 ≤ C * ‖step m‖ := mul_nonneg hC (norm_nonneg _)
    have hb : 0 ≤ 1 + C * ‖step m‖ := add_nonneg zero_le_one hterm
    have hcompare : 1 + C * ‖step m‖ ≤ Real.exp (C * ‖step m‖) := by
      simpa only [add_comm] using Real.add_one_le_exp (C * ‖step m‖)
    calc
      _ ≤ Real.exp (C * ‖step m‖) ^ m := pow_le_pow_left₀ hb hcompare _
      _ ≤ Real.exp (C * ‖step m‖) ^ (m + 1) := by
        rw [pow_succ]
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (Real.one_le_exp hterm)
            (pow_nonneg (Real.exp_pos _).le m)
      _ = _ := by
        rw [← Real.exp_nat_mul, mul_comm (↑(m + 1 : ℕ) : ℝ), mul_assoc, hnorm_step]
  change Tendsto (fun m : ℕ => F (step m) ^ (m + 1)) atTop _
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let K : ℝ := Real.exp (C * ‖T‖) * ‖T‖
  let δ : ℝ := ε / (K + 1)
  have hK : 0 ≤ K := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hK1 : 0 < K + 1 := add_pos_of_nonneg_of_pos hK zero_lt_one
  have hδ : 0 < δ := div_pos hε hK1
  have hlt : δ * K < ε := by
    calc
      δ * K < δ * (K + 1) := mul_lt_mul_of_pos_left (lt_add_of_pos_right _ zero_lt_one) hδ
      _ = ε := div_mul_cancel₀ _ hK1.ne'
  filter_upwards [hFbound, hEbound, hsmall δ hδ] with m hF hE hdiff
  rw [dist_eq_norm, ← hexact m]
  have hpow := norm_pow_succ_sub_pow_succ_le (F (step m)) (E (step m)) hF hE m
  have hcoef : 0 ≤ ((m : ℝ) + 1) * (1 + C * ‖step m‖) ^ m := by
    have hC : 0 ≤ C := add_nonneg (norm_nonneg _) zero_le_one
    exact mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one)
      (pow_nonneg (add_nonneg zero_le_one (mul_nonneg hC (norm_nonneg _))) m)
  calc
    _ ≤ ((m : ℝ) + 1) * (1 + C * ‖step m‖) ^ m * ‖F (step m) - E (step m)‖ := hpow
    _ ≤ ((m : ℝ) + 1) * (1 + C * ‖step m‖) ^ m * (δ * ‖step m‖) :=
      mul_le_mul_of_nonneg_left hdiff hcoef
    _ = δ * (1 + C * ‖step m‖) ^ m * ‖T‖ := by
      rw [← hnorm_step m, Nat.cast_succ]
      ring
    _ ≤ δ * K := by
      dsimp [K]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hgrowth m) hδ.le)
        (abs_nonneg T)
    _ < ε := hlt

end LeeYang6920
