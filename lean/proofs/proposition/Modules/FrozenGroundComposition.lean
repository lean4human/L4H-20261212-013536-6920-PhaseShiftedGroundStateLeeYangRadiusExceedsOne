import FrozenRadiusComposition
import FrozenGroundEndpoint

open Filter
open scoped Matrix Matrix.Norms.Operator Topology

namespace LeeYang6920

/-- The scalar correction for repeated imaginary-time evolution at ground energy E. -/
noncomputable def normalizedGibbsPower {n : ℕ}
    (H : Matrix (Occupation n) (Occupation n) ℂ) (E T : ℝ) (m : ℕ) :
    Matrix (Occupation n) (Occupation n) ℂ :=
  (Real.exp (((m + 1 : ℕ) : ℝ) * T * E) : ℂ) •
    (NormedSpace.exp ((-T) • H)) ^ (m + 1)

/-- A nonzero ground-space limit of the normalized powers inherits a strict radius. -/
theorem exists_gt_one_bitStable_projector_of_tendsto_normalizedGibbsPower
    {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (s : ℝ) (θ : Fin n → Fin n → ℝ) (hs : 0 ≤ s) (hs₁ : s < 1)
    (E : ℝ) (P : Matrix (Occupation n) (Occupation n) ℂ) (hP : P ≠ 0)
    (hlim : ∀ T : ℝ, 0 < T →
      Tendsto (normalizedGibbsPower (physicalHamiltonian G s θ) E T) atTop (𝓝 P)) :
    ∃ r : ℝ, 1 < r ∧ bitStable (fun _ => r) (kernelCoefficients P) := by
  obtain ⟨T, r, hT, hr, hGibbs⟩ := exists_time_gt_one_bitStable_frozenGibbs_exp hn G hG s θ hs hs₁
  let A := NormedSpace.exp ((-T) • physicalHamiltonian G s θ)
  let c : ℕ → ℂ := fun m => (Real.exp (((m + 1 : ℕ) : ℝ) * T * E) : ℂ)
  have hA : IsUnit A := Matrix.isUnit_exp _
  have hc (m : ℕ) : c m ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hconv : Tendsto (fun m : ℕ => c m • A ^ (m + 1)) atTop (𝓝 P) :=
    hlim T hT
  exact ⟨r, hr,
    bitStable_kernelCoefficients_of_tendsto_normalized_powers hr.le A P hA hGibbs c hc hP hconv⟩

end LeeYang6920
