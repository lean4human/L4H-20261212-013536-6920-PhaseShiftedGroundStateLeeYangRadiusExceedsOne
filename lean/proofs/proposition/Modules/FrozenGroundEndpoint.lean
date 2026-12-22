import FrozenPhysicalGenerator
import Target

open scoped BigOperators ComplexConjugate Matrix

namespace LeeYang6920

private theorem vacuumMonomial {n : ℕ} (x : Occupation n) :
    (Finset.univ.filter (fun i => x i = 1)).prod (0 : Fin n → ℂ) =
      if x = (0 : Occupation n) then 1 else 0 := by
  classical
  by_cases hx : x = 0
  · subst x
    simp
  · rw [ite_eq_right hx]
    have hbit (i : Fin n) : x i = 0 ∨ x i = 1 := by
      have h := (x i).isLt
      omega
    have hex : ∃ i, x i = 1 := by
      by_contra! h
      apply hx
      funext i
      exact (hbit i).resolve_right (h i)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) rfl

/-- Setting all input variables to zero selects the vacuum column. -/
theorem kernelPolynomial_zero_input {n : ℕ} (P : Matrix (Occupation n) (Occupation n) ℂ)
    (w : Fin n → ℂ) :
    kernelPolynomial P w 0 =
      ∑ y : Occupation n, P y 0 * (Finset.univ.filter (fun i => y i = 1)).prod w := by
  classical
  rw [kernelPolynomial_expansion]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_eq_single (0 : Occupation n)]
  · rw [vacuumMonomial, ite_eq_left rfl, mul_one]
  · intro x hx
    rw [vacuumMonomial, ite_eq_right hx, mul_zero]

/-- The vacuum column has the frozen normalization when the projector fixes every ground vector. -/
theorem frozen_vacuum_column_of_stable_projector {n : ℕ}
    (H P : Matrix (Occupation n) (Occupation n) ℂ) (E r : ℝ)
    (hr : 1 < r) (hP : P.IsHermitian) (hHP : H * P = (E : ℂ) • P)
    (hfix : ∀ u : Occupation n → ℂ, H *ᵥ u = (E : ℂ) • u → P *ᵥ u = u)
    (hstable : bitStable (fun _ => r) (kernelCoefficients P)) :
    let v : Occupation n → ℂ := fun y => P y 0
    v ≠ 0 ∧ H *ᵥ v = (E : ℂ) • v ∧
      (∀ u : Occupation n → ℂ, H *ᵥ u = (E : ℂ) • u →
        (∑ x : Occupation n, conj (u x) * ((if x = 0 then 1 else 0) - v x)) = 0) ∧
      ∀ w : Fin n → ℂ, (∀ i, ‖w i‖ < r) →
        (∑ y : Occupation n, v y * (Finset.univ.filter (fun i => y i = 1)).prod w) ≠ 0 := by
  classical
  dsimp only
  let v : Occupation n → ℂ := fun y => P y 0
  let e : Occupation n → ℂ := Pi.single 0 1
  have hve : P *ᵥ e = v := Matrix.mulVec_single_one P 0
  have hzero : (0 : ℝ) < r := zero_lt_one.trans hr
  have hpoly (w : Fin n → ℂ) (hw : ∀ i, ‖w i‖ < r) :
      (∑ y : Occupation n, v y * (Finset.univ.filter (fun i => y i = 1)).prod w) ≠ 0 := by
    change (∑ y : Occupation n, P y 0 *
        (Finset.univ.filter (fun i => y i = 1)).prod w) ≠ 0
    rw [← kernelPolynomial_zero_input P w]
    change evaluateBits (kernelCoefficients P) (Sum.elim w (0 : Fin n → ℂ)) ≠ 0
    apply hstable
    intro i
    cases i with
    | inl i => exact hw i
    | inr i => simpa only [Sum.elim_inr, Pi.zero_apply, norm_zero] using hzero
  change v ≠ 0 ∧ H *ᵥ v = (E : ℂ) • v ∧ _ ∧ _
  refine ⟨?_, ?_, ?_, hpoly⟩
  · intro hv
    apply hpoly 0 (fun _ => by simpa only [Pi.zero_apply, norm_zero] using hzero)
    simp [hv]
  · rw [← hve, Matrix.mulVec_mulVec, hHP, Matrix.smul_mulVec]
  · intro u hu
    have hrow : star u ᵥ* P = star u := by
      simpa only [Matrix.star_mulVec, hP.eq] using congrArg star (hfix u hu)
    have horth : star u ⬝ᵥ (e - v) = 0 := by
      rw [dotProduct_sub, ← hve, Matrix.dotProduct_mulVec, hrow, sub_self]
    calc
      _ = star u ⬝ᵥ (e - v) := by
        unfold dotProduct
        refine Finset.sum_congr rfl fun x _ => ?_
        change conj (u x) * ((if x = 0 then 1 else 0) - v x) =
          conj (u x) * (e x - v x)
        have he : (if x = (0 : Occupation n) then (1 : ℂ) else 0) = e x := by
          by_cases hx : x = 0
          · subst x
            rw [ite_eq_left rfl]
            change (1 : ℂ) = (Pi.single (0 : Occupation n) 1 : Occupation n → ℂ) 0
            rw [Pi.single_eq_same]
          · rw [ite_eq_right hx]
            change (0 : ℂ) = (Pi.single (0 : Occupation n) 1 : Occupation n → ℂ) x
            rw [Pi.single_eq_of_ne hx]
        rw [he]
      _ = 0 := horth

end LeeYang6920
