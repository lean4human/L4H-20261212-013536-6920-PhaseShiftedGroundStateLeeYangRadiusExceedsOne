import FrozenDampingBoundary

open Filter
open scoped BigOperators Matrix.Norms.Operator Topology

namespace LeeYang6920

private abbrev OccupationMatrix (n : ℕ) :=
  Matrix (Occupation n) (Occupation n) ℂ

private def occupationWeight {n : ℕ} (a : ℂ) (b : Occupation n) : ℂ :=
  ∏ i, if b i = 1 then a else 1

private def radiusDiagonal {n : ℕ} (a : ℂ) : OccupationMatrix n :=
  Matrix.diagonal (occupationWeight a)

private theorem radiusDiagonal_eq_diagonalBitMatrix {n : ℕ} (a : ℂ) :
    radiusDiagonal (n := n) a = diagonalBitMatrix (fun _ : Fin n => a) := by
  apply Matrix.ext
  intro y x
  rfl

private theorem radiusDiagonal_mul {n : ℕ} (a b : ℂ) :
    radiusDiagonal (n := n) a * radiusDiagonal b = radiusDiagonal (a * b) := by
  unfold radiusDiagonal
  rw [Matrix.diagonal_mul_diagonal]
  apply congrArg (Matrix.diagonal : (Occupation n → ℂ) → OccupationMatrix n)
  funext word
  unfold occupationWeight
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : word i = 1
  · simp only [ite_eq_left hi]
  · simp only [ite_eq_right hi, mul_one]

private theorem radiusDiagonal_one (n : ℕ) :
    radiusDiagonal (n := n) 1 = 1 := by
  unfold radiusDiagonal occupationWeight
  simp only [ite_self, Finset.prod_const_one, Matrix.diagonal_one]

private theorem bitMonomial_scale {ι : Type*} [Fintype ι] (a : ℂ)
    (bits : ι → Fin 2) (z : ι → ℂ) :
    bitMonomial bits (fun i => a * z i) =
      (∏ i, if bits i = 1 then a else 1) * bitMonomial bits z := by
  unfold bitMonomial
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : bits i = 1
  · simp only [ite_eq_left hi]
  · simp only [ite_eq_right hi, mul_one]

private theorem scaledKernel_evaluation {n : ℕ} (a : ℂ) (A : OccupationMatrix n)
    (z : Fin n ⊕ Fin n → ℂ) :
    evaluateBits (kernelCoefficients (radiusDiagonal a * A * radiusDiagonal a)) z =
      evaluateBits (kernelCoefficients A) (fun i => a * z i) := by
  unfold evaluateBits
  refine Finset.sum_congr rfl fun bits _ => ?_
  rw [bitMonomial_scale, Fintype.prod_sum_type]
  simp only [kernelCoefficients, radiusDiagonal, Matrix.mul_diagonal, Matrix.diagonal_mul,
    occupationWeight, Function.comp_apply]
  ring

private theorem bitStable_scaledKernel_iff {n : ℕ} (A : OccupationMatrix n)
    {r : ℝ} (hr : 0 < r) :
    bitStable (fun _ => 1)
        (kernelCoefficients (radiusDiagonal (r : ℂ) * A * radiusDiagonal (r : ℂ))) ↔
      bitStable (fun _ => r) (kernelCoefficients A) := by
  have hnorm : ‖(r : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  constructor
  · intro h z hz
    let w : Fin n ⊕ Fin n → ℂ := fun i => (r : ℂ)⁻¹ * z i
    have hw (i : Fin n ⊕ Fin n) : ‖w i‖ < 1 := by
      change ‖(r : ℂ)⁻¹ * z i‖ < 1
      rw [norm_mul, norm_inv, hnorm]
      exact (inv_mul_lt_one₀ hr).mpr (hz i)
    have he : (fun i => (r : ℂ) * w i) = z := by
      funext i
      change (r : ℂ) * ((r : ℂ)⁻¹ * z i) = z i
      rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), one_mul]
    have hnonzero := h w hw
    rw [scaledKernel_evaluation, he] at hnonzero
    exact hnonzero
  · intro h z hz
    rw [scaledKernel_evaluation]
    refine h _ fun i => ?_
    rw [norm_mul, hnorm]
    simpa only [mul_one] using mul_lt_mul_of_pos_left (hz i) hr

/-- Composition preserves radius r ≥ 1 for square occupation kernels with nonzero product. -/
theorem bitStable_kernelCoefficients_mul_of_one_le {n : ℕ} {r : ℝ} (hr : 1 ≤ r)
    (A B : OccupationMatrix n) (hA : bitStable (fun _ => r) (kernelCoefficients A))
    (hB : bitStable (fun _ => r) (kernelCoefficients B)) (hAB : A * B ≠ 0) :
    bitStable (fun _ => r) (kernelCoefficients (A * B)) := by
  have hr₀ := zero_lt_one.trans_le hr
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀.ne'
  let D : OccupationMatrix n := radiusDiagonal (r : ℂ)
  let J : OccupationMatrix n := radiusDiagonal ((r : ℂ)⁻¹)
  have hDJ : D * J = 1 := by
    change radiusDiagonal (r : ℂ) * radiusDiagonal ((r : ℂ)⁻¹) = _
    rw [radiusDiagonal_mul, mul_inv_cancel₀ hrc, radiusDiagonal_one]
  have hJD : J * D = 1 := by
    change radiusDiagonal ((r : ℂ)⁻¹) * radiusDiagonal (r : ℂ) = _
    rw [radiusDiagonal_mul, inv_mul_cancel₀ hrc, radiusDiagonal_one]
  let A' := D * A * D
  let B' := D * B * D
  have hA' : bitStable (fun _ => 1) (kernelCoefficients A') :=
    (bitStable_scaledKernel_iff A hr₀).mpr hA
  have hB' : bitStable (fun _ => 1) (kernelCoefficients B') :=
    (bitStable_scaledKernel_iff B hr₀).mpr hB
  have hJ' : bitStable (fun _ => 1) (kernelCoefficients (J * J)) := by
    change bitStable (fun _ => 1) (kernelCoefficients
      (radiusDiagonal ((r : ℂ)⁻¹) * radiusDiagonal ((r : ℂ)⁻¹)))
    rw [radiusDiagonal_mul, radiusDiagonal_eq_diagonalBitMatrix]
    apply bitStable_diagonalBitMatrix
    intro _
    have hnorm : ‖(r : ℂ)⁻¹‖ ≤ 1 := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀]
      exact inv_le_one_of_one_le₀ hr
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hnorm).trans hnorm
  have he : (A' * (J * J)) * B' = D * (A * B) * D := by
    change ((D * A * D) * (J * J)) * (D * B * D) = _
    calc
      _ = ((D * A) * (D * J)) * ((J * D) * (B * D)) := by simp only [mul_assoc]
      _ = _ := by simp only [hDJ, hJD, mul_one, one_mul, mul_assoc]
  have hn : (A' * (J * J)) * B' ≠ 0 := by
    intro hz
    apply hAB
    have hcongr := congrArg (fun M : OccupationMatrix n => J * M * J) (he.symm.trans hz)
    have hleft : J * (D * (A * B) * D) * J = A * B := by
      calc
        _ = (J * D) * ((A * B) * (D * J)) := by simp only [mul_assoc]
        _ = _ := by rw [hJD, hDJ, one_mul, mul_one]
    simpa only [hleft, mul_zero, zero_mul] using hcongr
  have hn' : A' * (J * J) ≠ 0 := by
    intro hz
    exact hn (by rw [hz, zero_mul])
  have hmid := bitStable_kernelCoefficients_mul A' (J * J) hA' hJ' hn'
  have hprod := bitStable_kernelCoefficients_mul (A' * (J * J)) B' hmid hB' hn
  rw [he] at hprod
  exact (bitStable_scaledKernel_iff (A * B) hr₀).mp hprod

/-- Multiplication by a nonzero scalar preserves the kernel radius. -/
theorem bitStable_kernelCoefficients_smul_of_ne_zero {n : ℕ} {r : ℝ}
    (c : ℂ) (hc : c ≠ 0) (A : OccupationMatrix n)
    (hA : bitStable (fun _ => r) (kernelCoefficients A)) :
    bitStable (fun _ => r) (kernelCoefficients (c • A)) := by
  intro z hz
  have he : evaluateBits (kernelCoefficients (c • A)) z =
      c * evaluateBits (kernelCoefficients A) z := by
    simp only [evaluateBits, kernelCoefficients, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc]
  rw [he]
  exact mul_ne_zero hc (hA z hz)

/-- Every positive power retains the common radius when the kernel matrix is a unit. -/
theorem bitStable_kernelCoefficients_pow_succ {n : ℕ} {r : ℝ} (hr : 1 ≤ r)
    (A : OccupationMatrix n) (hunit : IsUnit A)
    (hA : bitStable (fun _ => r) (kernelCoefficients A)) (m : ℕ) :
    bitStable (fun _ => r) (kernelCoefficients (A ^ (m + 1))) := by
  induction m with
  | zero => simpa only [zero_add, pow_one] using hA
  | succ m ih =>
      rw [pow_succ A (m + 1)]
      apply bitStable_kernelCoefficients_mul_of_one_le hr _ _ ih hA
      intro hz
      exact not_isUnit_zero (hz ▸ ((hunit.pow (m + 1)).mul hunit))

/-- A nonzero limit of nonzero scalar normalizations of positive powers keeps the radius. -/
theorem bitStable_kernelCoefficients_of_tendsto_normalized_powers {n : ℕ} {r : ℝ}
    (hr : 1 ≤ r) (A P : OccupationMatrix n) (hunit : IsUnit A)
    (hA : bitStable (fun _ => r) (kernelCoefficients A))
    (c : ℕ → ℂ) (hc : ∀ m, c m ≠ 0) (hP : P ≠ 0)
    (hlim : Tendsto (fun m : ℕ => c m • A ^ (m + 1)) atTop (𝓝 P)) :
    bitStable (fun _ => r) (kernelCoefficients P) := by
  refine bitStable_kernelCoefficients_of_tendsto
    (fun _ => zero_lt_one.trans_le hr) hlim (Eventually.of_forall fun m => ?_) hP
  exact bitStable_kernelCoefficients_smul_of_ne_zero _ (hc m) _
    (bitStable_kernelCoefficients_pow_succ hr A hunit hA m)

end LeeYang6920
