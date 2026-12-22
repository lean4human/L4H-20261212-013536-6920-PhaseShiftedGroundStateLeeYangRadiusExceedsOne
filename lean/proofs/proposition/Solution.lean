import Target
import FrozenGroundSpectrum

open LeeYang6920
open scoped Matrix

theorem wishpool_solution : wishpool_target_prop := by
  classical
  unfold wishpool_target_prop
  intro n hn G hG s hs hs₁ θ hθ
  obtain ⟨E, P, hPne, hP, hHP, hfix, hmin, hlim⟩ :=
    exists_ground_projector_tendsto_normalizedGibbsPower (physicalHamiltonian G s θ)
      (physicalHamiltonian_isHermitian G s θ)
  obtain ⟨r, hr, hstable⟩ :=
    exists_gt_one_bitStable_projector_of_tendsto_normalizedGibbsPower
      hn G hG s θ hs hs₁ E P hPne hlim
  obtain ⟨hv, heig, horth, hpoly⟩ :=
    frozen_vacuum_column_of_stable_projector (physicalHamiltonian G s θ) P E r
      hr hP hHP hfix hstable
  refine ⟨E, fun y => P y 0, hv, ?_, ?_, ?_, r, hr, hpoly⟩
  · intro y
    change (physicalHamiltonian G s θ *ᵥ (fun x => P x 0)) y = (E : ℂ) * P y 0
    exact congrFun heig y
  · intro E' u hu heu
    apply hmin E' u hu
    funext y
    exact heu y
  · intro u hu
    apply horth u
    funext y
    exact hu y
