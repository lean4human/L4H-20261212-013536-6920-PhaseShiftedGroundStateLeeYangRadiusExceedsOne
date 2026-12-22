import FrozenDampedStability
import FrozenStrangLimit
import Mathlib.Analysis.Complex.Convex
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening

open Set Filter
open scoped BigOperators Matrix.Norms.Operator Topology

namespace LeeYang6920

private abbrev DampedMatrix (n : ℕ) := Matrix (Occupation n) (Occupation n) ℂ
private abbrev KernelPoint (n : ℕ) := Fin n ⊕ Fin n → ℂ

/-- A continuous condition along a compact fiber persists uniformly in the first parameter. -/
private theorem eventually_forall_mem_compact {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {K : Set Y} {S : Set (X × Y)} (hK : IsCompact K) (hS : IsOpen S)
    (h : ∀ y ∈ K, (x, y) ∈ S) : ∀ᶠ t in 𝓝 x, ∀ y ∈ K, (t, y) ∈ S := by
  have ht : S ∈ (𝓝 x) ×ˢ (𝓝ˢ K) :=
    hK.mem_prod_nhdsSet_of_forall fun y hy => by
      rw [← nhds_prod_eq]
      exact hS.mem_nhds (h y hy)
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp ht
  refine mem_of_superset hU fun t ht y hy => hUV ⟨ht, ?_⟩
  exact mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hV y hy)

private theorem continuous_kernelEvaluation {n : ℕ} :
    Continuous (fun p : DampedMatrix n × KernelPoint n =>
      evaluateBits (kernelCoefficients p.1) p.2) := by
  unfold evaluateBits kernelCoefficients bitMonomial
  apply continuous_finsetSum
  intro b _
  apply Continuous.mul (continuous_fst.matrix_elem (b ∘ Sum.inl) (b ∘ Sum.inr))
  apply continuous_finsetProd
  intro i _
  by_cases hi : b i = 1
  · have hcoord : Continuous (fun p : DampedMatrix n × KernelPoint n => p.2 i) :=
      (continuous_apply i).comp'
        (continuous_snd : Continuous (Prod.snd : DampedMatrix n × KernelPoint n → KernelPoint n))
    simpa only [ite_eq_left hi] using hcoord
  · simpa only [ite_eq_right hi] using
      (continuous_const : Continuous (fun _ : DampedMatrix n × KernelPoint n => (1 : ℂ)))

private theorem differentiable_kernelEvaluation {n : ℕ} {A : ℂ → DampedMatrix n}
    (hA : Differentiable ℂ A) (z : KernelPoint n) :
    Differentiable ℂ (fun damping => evaluateBits (kernelCoefficients (A damping)) z) := by
  unfold evaluateBits kernelCoefficients
  apply Differentiable.fun_sum
  intro b _
  let E := Matrix.entryLinearMap ℂ ℂ (b ∘ Sum.inl) (b ∘ Sum.inr)
  let e : DampedMatrix n →L[ℂ] ℂ := ⟨E, E.continuous_of_finiteDimensional⟩
  have he : Differentiable ℂ (fun damping => A damping (b ∘ Sum.inl) (b ∘ Sum.inr)) :=
    e.differentiable.comp hA
  exact he.mul_const _

/-- Moving the damping parameter subtracts exactly that parameter times the number operator. -/
theorem physicalEvolutionGenerator_eq_zero_sub_number {n : ℕ} (G : SimpleGraph (Fin n))
    (s : ℝ) (θ : Fin n → Fin n → ℝ) (damping : ℂ) :
    physicalEvolutionGenerator G s θ damping =
      physicalEvolutionGenerator G s θ 0 - damping • physicalNumber := by
  simp only [physicalEvolutionGenerator, sub_zero, sub_smul]
  abel

/-- The comparison exponential has the exact per-occupied-site weight exp(-1). -/
theorem exp_neg_physicalNumber {n : ℕ} :
    NormedSpace.exp (-(physicalNumber (n := n))) =
      diagonalBitMatrix (fun _ : Fin n => Complex.exp (-1)) := by
  let occ : Occupation n → ℂ := fun b => ∑ i : Fin n, if b i = 1 then 1 else 0
  have hn : physicalNumber (n := n) = Matrix.diagonal occ := by
    classical
    apply Matrix.ext
    intro y x
    simp only [physicalNumber, frozenSiteNumber, Matrix.sum_apply, Matrix.diagonal_apply, occ]
    by_cases hyx : y = x
    · simp only [ite_eq_left hyx]
    · simp only [ite_eq_right hyx, Finset.sum_const_zero]
  rw [hn, Matrix.diagonal_neg, Matrix.exp_diagonal]
  apply Matrix.ext
  intro y x
  by_cases hyx : y = x
  · subst x
    simp only [diagonalBitMatrix, Matrix.of_apply, Matrix.diagonal_apply_eq]
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
    change Complex.exp (-(∑ i : Fin n, if y i = 1 then (1 : ℂ) else 0)) = _
    rw [← Finset.sum_neg_distrib, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : y i = 1
    · simp only [ite_eq_left hi]
    · simp only [ite_eq_right hi, neg_zero, Complex.exp_zero]
  · rw [Matrix.diagonal_apply_ne _ hyx]
    simp only [diagonalBitMatrix, Matrix.of_apply, ite_eq_right hyx]

private theorem comparison_nonzero {n : ℕ} (z : KernelPoint n)
    (hz : ∀ i, ‖z i‖ ≤ 1) :
    evaluateBits (kernelCoefficients (NormedSpace.exp (-(physicalNumber (n := n))))) z ≠ 0 := by
  let w := z ∘ Sum.inl
  let v := z ∘ Sum.inr
  have hsplit : Sum.elim w v = z := by
    funext i
    cases i <;> rfl
  rw [exp_neg_physicalNumber, ← hsplit]
  change kernelPolynomial (diagonalBitMatrix (fun _ => Complex.exp (-1))) w v ≠ 0
  rw [kernelPolynomial_diagonalBitMatrix]
  have hq : ‖Complex.exp (-1)‖ < 1 := by
    rw [Complex.norm_exp, Complex.neg_re, Complex.one_re, Real.exp_lt_one_iff]
    exact neg_neg_of_pos zero_lt_one
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  have hnorm : ‖Complex.exp (-1) * w i * v i‖ < 1 := by
    rw [norm_mul, norm_mul]
    exact ((mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (hz (.inr i))).trans
      (mul_le_of_le_one_right (norm_nonneg _) (hz (.inl i)))).trans_lt hq
  intro he
  have hv : Complex.exp (-1) * w i * v i = -1 := by
    calc
      _ = (1 + Complex.exp (-1) * w i * v i) - 1 := by abel
      _ = -1 := by rw [he, zero_sub]
  rw [hv, norm_neg, norm_one] at hnorm
  exact (lt_irrefl (1 : ℝ)) hnorm

/-- For one positive time, damping at its reciprocal gives a nonzero comparison
value at every point of the closed unit polydisk. -/
theorem exists_small_time_damping_comparison {n : ℕ} (G : SimpleGraph (Fin n))
    (s : ℝ) (θ : Fin n → Fin n → ℝ) :
    ∃ T : ℝ, 0 < T ∧ ∀ z : KernelPoint n, (∀ i, ‖z i‖ ≤ 1) →
      evaluateBits (kernelCoefficients
        (NormedSpace.exp (T • physicalEvolutionGenerator G s θ ((T⁻¹ : ℝ) : ℂ)))) z ≠ 0 := by
  let K : Set (KernelPoint n) := Metric.closedBall 0 1
  let A : ℝ → DampedMatrix n := fun t =>
    NormedSpace.exp (t • physicalEvolutionGenerator G s θ 0 - physicalNumber)
  have hA : Continuous A :=
    NormedSpace.exp_continuous.comp ((continuous_id.smul continuous_const).sub continuous_const)
  let F : ℝ × KernelPoint n → ℂ := fun p => evaluateBits (kernelCoefficients (A p.1)) p.2
  have hF : Continuous F :=
    continuous_kernelEvaluation.comp ((hA.comp continuous_fst).prodMk continuous_snd)
  have h : ∀ᶠ t : ℝ in 𝓝 0, ∀ z ∈ K, F (t, z) ≠ 0 :=
    eventually_forall_mem_compact (isCompact_closedBall _ _)
      (isOpen_ne_fun hF continuous_const) fun z hz => by
        have hz' := (pi_norm_le_iff_of_nonneg zero_le_one).mp (mem_closedBall_zero_iff.mp hz)
        change F (0, z) ≠ 0
        simpa only [F, A, zero_smul, zero_sub] using comparison_nonzero z hz'
  have h' : ∀ᶠ t : ℝ in 𝓝[>] 0, (∀ z ∈ K, F (t, z) ≠ 0) ∧ 0 < t :=
    (h.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨T, hTval, hT⟩ := h'.exists
  refine ⟨T, hT, fun z hz => ?_⟩
  have hscale : T • (((T⁻¹ : ℝ) : ℂ) • (physicalNumber (n := n))) = physicalNumber := by
    calc
      _ = T • (T⁻¹ • (physicalNumber (n := n))) :=
        congrArg (fun M : DampedMatrix n => T • M)
          (RCLike.real_smul_eq_coe_smul (K := ℂ) (T⁻¹) (physicalNumber (n := n))).symm
      _ = _ := smul_inv_smul₀ hT.ne' _
  have he : T • physicalEvolutionGenerator G s θ ((T⁻¹ : ℝ) : ℂ) =
      T • physicalEvolutionGenerator G s θ 0 - physicalNumber := by
    rw [physicalEvolutionGenerator_eq_zero_sub_number, smul_sub, hscale]
  rw [he]
  exact hTval z (mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg zero_le_one).mpr hz))

/-- Radial substitution tends locally uniformly to the unscaled kernel evaluation. -/
private theorem tendstoLocallyUniformlyOn_radial {n : ℕ} {A : ℂ → DampedMatrix n}
    (hA : Continuous A) (z : KernelPoint n) {U : Set ℂ} (hU : IsOpen U) :
    TendstoLocallyUniformlyOn
      (fun ρ : ℝ => fun damping => evaluateBits (kernelCoefficients (A damping)) (ρ • z))
      (fun damping => evaluateBits (kernelCoefficients (A damping)) z) (𝓝[<] (1 : ℝ)) U := by
  let F : ℝ × ℂ → ℂ := fun p => evaluateBits (kernelCoefficients (A p.2)) (p.1 • z)
  let f : ℂ → ℂ := fun damping => evaluateBits (kernelCoefficients (A damping)) z
  have hF : Continuous F := continuous_kernelEvaluation.comp
    ((hA.comp continuous_snd).prodMk (continuous_fst.smul continuous_const))
  have hf : Continuous f := continuous_kernelEvaluation.comp (hA.prodMk continuous_const)
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mpr
  intro K _ hK
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have ho : IsOpen {p : ℝ × ℂ | dist (f p.2) (F p) < ε} :=
    isOpen_lt ((hf.comp continuous_snd).dist hF) continuous_const
  have h := eventually_forall_mem_compact hK ho fun damping _ => by
    change dist (f damping) (F (1, damping)) < ε
    simpa only [f, F, one_smul, dist_self] using hε
  exact h.filter_mono nhdsWithin_le_nhds

/-- For a suitable positive time the damped exponential has no zero on the
closed unit polydisk for every damping parameter in the open right half-plane. -/
theorem exists_time_closedUnit_physicalEvolution_exp {n : ℕ} (G : SimpleGraph (Fin n))
    (s : ℝ) (θ : Fin n → Fin n → ℝ) (hs : 0 ≤ s) (hs₁ : s < 1) :
    ∃ T : ℝ, 0 < T ∧ ∀ damping : ℂ, 0 < damping.re → ∀ z : KernelPoint n, (∀ i, ‖z i‖ ≤ 1) →
      evaluateBits (kernelCoefficients
        (NormedSpace.exp (T • physicalEvolutionGenerator G s θ damping))) z ≠ 0 := by
  obtain ⟨T, hT, hcomparison⟩ := exists_small_time_damping_comparison G s θ
  let U : Set ℂ := {damping | 0 < damping.re}
  let A : ℂ → DampedMatrix n := fun damping =>
    NormedSpace.exp (T • physicalEvolutionGenerator G s θ damping)
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hgen : Differentiable ℂ (fun damping : ℂ => T • physicalEvolutionGenerator G s θ damping) := by
    have he : (fun damping : ℂ => T • physicalEvolutionGenerator G s θ damping) =
        fun damping : ℂ => T • (physicalEvolutionGenerator G s θ 0 - damping • physicalNumber) :=
      funext fun damping => congrArg (fun M : DampedMatrix n => T • M)
        (physicalEvolutionGenerator_eq_zero_sub_number G s θ damping)
    rw [he]
    exact ((differentiable_const _).sub (differentiable_id.smul_const _)).const_smul T
  have hExp : Differentiable ℂ (NormedSpace.exp : DampedMatrix n → DampedMatrix n) :=
    fun M => (NormedSpace.exp_analytic (𝕂 := ℂ) M).differentiableAt
  have hA : Differentiable ℂ A := hExp.comp hgen
  refine ⟨T, hT, fun damping hDamping z hz => ?_⟩
  have hlim := tendstoLocallyUniformlyOn_radial hA.continuous z hU
  have hdiff : ∀ᶠ ρ : ℝ in 𝓝[<] 1,
      DifferentiableOn ℂ (fun ζ => evaluateBits (kernelCoefficients (A ζ)) (ρ • z)) U :=
    Eventually.of_forall fun ρ => (differentiable_kernelEvaluation hA (ρ • z)).differentiableOn
  have hnz : ∀ᶠ ρ : ℝ in 𝓝[<] 1,
      ∀ ζ ∈ U, evaluateBits (kernelCoefficients (A ζ)) (ρ • z) ≠ 0 := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from zero_lt_one)] with ρ hρ
    intro ζ hζ
    apply bitStable_physicalEvolution_exp G s θ ζ T hs hs₁ (le_of_lt hζ) hT
    intro i
    change ‖ρ • z i‖ < 1
    rw [norm_smul_of_nonneg hρ.1.le]
    exact (mul_le_of_le_one_right hρ.1.le (hz i)).trans_lt hρ.2
  rcases hurwitzOn hU hc hlim hdiff hnz with he | hn
  · have hcomp : (((T⁻¹ : ℝ) : ℂ)) ∈ U := by
      change 0 < (((T⁻¹ : ℝ) : ℂ)).re
      rw [Complex.ofReal_re]
      exact inv_pos.mpr hT
    exact False.elim ((hcomparison z hz) (he hcomp))
  · exact hn damping hDamping

/-- Closed-unit-polydisk nonvanishing enlarges to a common radius strictly above one. -/
theorem exists_gt_one_bitStable_kernel_of_closedUnit {n : ℕ} (A : DampedMatrix n)
    (hn : ∀ z : KernelPoint n, (∀ i, ‖z i‖ ≤ 1) →
      evaluateBits (kernelCoefficients A) z ≠ 0) :
    ∃ r : ℝ, 1 < r ∧ bitStable (fun _ => r) (kernelCoefficients A) := by
  let K : Set (KernelPoint n) := Metric.closedBall 0 1
  let U : Set (KernelPoint n) := {z | evaluateBits (kernelCoefficients A) z ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun
    (continuous_kernelEvaluation.comp (continuous_const.prodMk continuous_id)) continuous_const
  have hKU : K ⊆ U := fun z hz =>
    hn z ((pi_norm_le_iff_of_nonneg zero_le_one).mp (mem_closedBall_zero_iff.mp hz))
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨δ, hδ, hδsub⟩ := hK.exists_thickening_subset_open hU hKU
  let r := 1 + δ
  have hr : 1 < r := lt_add_of_pos_right 1 hδ
  have hr0 : 0 < r := zero_lt_one.trans hr
  refine ⟨r, hr, fun z hz => hδsub ?_⟩
  have hzn : ‖z‖ < r := (pi_norm_lt_iff hr0).mpr hz
  let y : KernelPoint n := r⁻¹ • z
  have hy : y ∈ K := by
    apply mem_closedBall_zero_iff.mpr
    rw [show ‖y‖ = r⁻¹ * ‖z‖ from norm_smul_of_nonneg (inv_nonneg.mpr hr0.le) z]
    exact (inv_mul_le_one₀ hr0).mpr hzn.le
  refine Metric.mem_thickening_iff.mpr ⟨y, hy, ?_⟩
  have hc : 0 < 1 - r⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hr)
  rw [dist_eq_norm, show z - y = (1 - r⁻¹) • z by
    rw [sub_smul, one_smul], norm_smul_of_nonneg hc.le]
  calc
    (1 - r⁻¹) * ‖z‖ < (1 - r⁻¹) * r := mul_lt_mul_of_pos_left hzn hc
    _ = δ := by rw [sub_mul, one_mul, inv_mul_cancel₀ hr0.ne']; exact add_sub_cancel_left 1 δ

private theorem evaluateBits_kernelCoefficients_smul {n : ℕ}
    (a : ℂ) (A : DampedMatrix n) (z : KernelPoint n) :
    evaluateBits (kernelCoefficients (a • A)) z =
      a * evaluateBits (kernelCoefficients A) z := by
  simp only [evaluateBits, kernelCoefficients, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

/-- The frozen Gibbs operator has a kernel stable at a radius strictly above one
for some positive time. -/
theorem exists_time_gt_one_bitStable_frozenGibbs_exp {n : ℕ} (hn : 2 ≤ n)
    (G : SimpleGraph (Fin n)) (hG : G.Connected) (s : ℝ)
    (θ : Fin n → Fin n → ℝ) (hs : 0 ≤ s) (hs₁ : s < 1) :
    ∃ T r : ℝ, 0 < T ∧ 1 < r ∧ bitStable (fun _ => r)
      (kernelCoefficients (NormedSpace.exp ((-T) • physicalHamiltonian G s θ))) := by
  obtain ⟨T, hT, hclosed⟩ := exists_time_closedUnit_physicalEvolution_exp G s θ hs hs₁
  have hμ := physicalDampingThreshold_pos hn G hG s hs hs₁
  refine ⟨T, ?_⟩
  have hGibbs : ∀ z : KernelPoint n, (∀ i, ‖z i‖ ≤ 1) →
      evaluateBits (kernelCoefficients (NormedSpace.exp ((-T) • physicalHamiltonian G s θ))) z ≠ 0 := by
    intro z hz
    rw [← physicalEvolution_at_threshold G s θ T, evaluateBits_kernelCoefficients_smul]
    apply mul_ne_zero
    · exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    · exact hclosed (physicalDampingThreshold G s : ℂ)
        (by simpa only [Complex.ofReal_re] using hμ) z hz
  obtain ⟨r, hr, hStable⟩ := exists_gt_one_bitStable_kernel_of_closedUnit _ hGibbs
  exact ⟨r, hT, hr, hStable⟩

end LeeYang6920
