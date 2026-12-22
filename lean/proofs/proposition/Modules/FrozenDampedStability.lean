import BitPolynomialLimit
import FrozenPhysicalGenerator

open Filter
open scoped Matrix.Norms.Operator Topology

namespace LeeYang6920

/-- Stability of the damped exponential on the open unit polydisk, using the
ordered affine gate powers. -/
theorem bitStable_physicalEvolution_exp {n : ℕ} (G : SimpleGraph (Fin n))
    (s : ℝ) (θ : Fin n → Fin n → ℝ) (damping : ℂ) (T : ℝ)
    (hs : 0 ≤ s) (hs₁ : s < 1) (hDamping : 0 ≤ damping.re) (hT : 0 < T) :
    bitStable (fun _ => 1)
      (kernelCoefficients (NormedSpace.exp (T • physicalEvolutionGenerator G s θ damping))) := by
  let step : ℕ → ℝ := fun m => T / ((m + 1 : ℕ) : ℝ)
  have hstep : Tendsto step atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat T).comp (tendsto_add_atTop_nat 1)
  have hpos : ∀ᶠ m in atTop, 0 < step m :=
    Eventually.of_forall fun m => div_pos hT (Nat.cast_pos.mpr (Nat.succ_pos m))
  have hrate := physicalSiteRate_re_nonneg G s hs hs₁.le damping hDamping
  have hstable := eventually_bitStable_frozenGateProduct_pow G s θ
    (physicalSiteRate G s damping) hs hs₁ hrate step (fun m => m + 1) hstep hpos
  have hlim := tendsto_frozenGateProduct_pow_physical G s θ damping T
  have hn : NormedSpace.exp (T • physicalEvolutionGenerator G s θ damping) ≠ 0 :=
    fun he => not_isUnit_zero (he ▸ Matrix.isUnit_exp (T • physicalEvolutionGenerator G s θ damping))
  exact bitStable_kernelCoefficients_of_tendsto (fun _ => zero_lt_one) hlim hstable hn

end LeeYang6920
