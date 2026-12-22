import BitPolynomialContraction
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.Connected

open scoped BigOperators

namespace LeeYang6920

private theorem differentiable_evaluateBits {ι : Type*} [Fintype ι] [DecidableEq ι]
    (coefficients : (ι → Fin 2) → ℂ) :
    Differentiable ℂ (evaluateBits coefficients : (ι → ℂ) → ℂ) := by
  classical
  unfold evaluateBits bitMonomial
  apply Differentiable.fun_sum
  intro bits _
  apply Differentiable.const_mul
  have hfactor (i : ι) : Differentiable ℂ (fun z : ι → ℂ => if bits i = 1 then z i else 1) := by
    by_cases hi : bits i = 1
    · simpa only [ite_eq_left hi] using (differentiable_apply (𝕜 := ℂ) i :
          Differentiable ℂ (fun z : ι → ℂ => z i))
    · simp only [ite_eq_right hi]
      exact differentiable_const _
  have hprod (t : Finset ι) :
      Differentiable ℂ (fun z : ι → ℂ => ∏ i ∈ t, if bits i = 1 then z i else 1) := by
    induction t using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (differentiable_const (1 : ℂ) :
        Differentiable ℂ (fun _ : ι → ℂ => (1 : ℂ)))
    | insert i t hi ih =>
        simp only [Finset.prod_insert hi]
        exact Differentiable.mul (hfactor i) ih
  exact hprod Finset.univ

/-- At the boundary product of one, the contraction is either zero throughout the spectator
polydisk or zero-free there. -/
theorem bitStable_contractPair_boundary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {coefficients : (Fin 2 ⊕ ι → Fin 2) → ℂ} {r s : ℝ} {radii : ι → ℝ}
    (hr : 0 < r) (hs : 0 < s) (hrs : r * s = 1)
    (h : bitStable (Sum.elim ![r, s] radii) coefficients) :
    bitStable radii (contractPair coefficients) ∨
      ∀ z : ι → ℂ, (∀ i, ‖z i‖ < radii i) → evaluateBits (contractPair coefficients) z = 0 := by
  classical
  let U : Set (ι → ℂ) := Set.univ.pi fun i => Metric.ball (0 : ℂ) (radii i)
  have hmem (z : ι → ℂ) : z ∈ U ↔ ∀ i, ‖z i‖ < radii i := by
    simp [U, Set.mem_pi]
  let a := evaluateBits (pairSlice coefficients 0 0)
  let b := evaluateBits (pairSlice coefficients 1 0)
  let c := evaluateBits (pairSlice coefficients 0 1)
  let d := evaluateBits (pairSlice coefficients 1 1)
  have hslice (z : ι → ℂ) (hz : z ∈ U) :
      ∀ u : ℂ, ‖u‖ < r → ∀ v : ℂ, ‖v‖ < s →
        a z + b z * u + (c z + d z * u) * v ≠ 0 := by
    intro u hu v hv
    change evaluateBits (pairSlice coefficients 0 0) z +
      evaluateBits (pairSlice coefficients 1 0) z * u +
      (evaluateBits (pairSlice coefficients 0 1) z +
        evaluateBits (pairSlice coefficients 1 1) z * u) * v ≠ 0
    rw [← evaluateBits_split_pair coefficients u v z]
    apply h (Sum.elim ![u, v] z)
    intro i
    cases i with
    | inl i =>
        have hpair : ∀ j : Fin 2, ‖![u, v] j‖ < ![r, s] j :=
          Fin.forall_fin_two.mpr ⟨hu, hv⟩
        exact hpair i
    | inr i => exact (hmem z).mp hz i
  have ha (z : ι → ℂ) (hz : z ∈ U) : a z ≠ 0 := by
    simpa only [norm_zero, mul_zero, add_zero] using
      hslice z hz 0 (by simpa only [norm_zero] using hr) 0
        (by simpa only [norm_zero] using hs)
  have hnorm (z : ι → ℂ) (hz : z ∈ U) : ‖d z / a z‖ ≤ 1 := by
    have hbound := bivariate_coefficient_bound (a z) (b z) (c z) (d z) hr hs (hslice z hz)
    rw [hrs, one_mul] at hbound
    rw [Complex.norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr (ha z hz))).mpr (by simpa only [one_mul] using hbound)
  by_cases hzero : ∃ z ∈ U, a z + d z = 0
  · obtain ⟨z₀, hz₀, hzero⟩ := hzero
    have hquot : d z₀ / a z₀ = -1 := by
      apply (div_eq_iff (ha z₀ hz₀)).mpr
      rw [neg_one_mul]
      calc
        d z₀ = (a z₀ + d z₀) - a z₀ := by ring
        _ = -a z₀ := by rw [hzero, zero_sub]
    have hmax : IsMaxOn (norm ∘ fun z => d z / a z) U z₀ := by
      apply isMaxOn_iff.mpr
      intro z hz
      change ‖d z / a z‖ ≤ ‖d z₀ / a z₀‖
      rw [hquot, norm_neg, norm_one]
      exact hnorm z hz
    have hUopen : IsOpen U :=
      isOpen_set_pi Set.finite_univ fun _ _ => Metric.isOpen_ball
    have hUconn : IsPreconnected U :=
      isPreconnected_univ_pi fun _ => Metric.isPreconnected_ball
    have hda : DifferentiableOn ℂ a U :=
      (differentiable_evaluateBits (pairSlice coefficients 0 0)).differentiableOn
    have hdd : DifferentiableOn ℂ d U :=
      (differentiable_evaluateBits (pairSlice coefficients 1 1)).differentiableOn
    have hdiff : DifferentiableOn ℂ (fun z => d z / a z) U := by
      rw [show (fun z => d z / a z) = d * a⁻¹ from funext fun z => div_eq_mul_inv (d z) (a z)]
      exact hdd.mul (hda.inv ha)
    have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hUconn hUopen hdiff hz₀ hmax
    right
    intro z hz
    have hzU : z ∈ U := (hmem z).mpr hz
    have hzquot : d z / a z = d z₀ / a z₀ := heq hzU
    rw [hquot] at hzquot
    have hdz := (div_eq_iff (ha z hzU)).mp hzquot
    rw [neg_one_mul] at hdz
    rw [evaluateBits_contract_pair]
    change a z + d z = 0
    rw [hdz, add_neg_cancel]
  · left
    intro z hz
    rw [evaluateBits_contract_pair]
    exact fun heq => hzero ⟨z, (hmem z).mpr hz, heq⟩

end LeeYang6920
