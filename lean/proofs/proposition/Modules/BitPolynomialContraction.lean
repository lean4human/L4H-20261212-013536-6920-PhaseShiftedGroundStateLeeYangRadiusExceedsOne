import BivariateContraction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi

open scoped BigOperators

namespace LeeYang6920

/-- The monomial determined by a binary occupation word. -/
def bitMonomial {ι : Type*} [Fintype ι] (bits : ι → Fin 2) (z : ι → ℂ) : ℂ :=
  ∏ i, if bits i = 1 then z i else 1

/-- Evaluation of the multiaffine polynomial with the given occupation coefficients. -/
def evaluateBits {ι : Type*} [Fintype ι] [DecidableEq ι] (coefficients : (ι → Fin 2) → ℂ)
    (z : ι → ℂ) : ℂ :=
  ∑ bits, coefficients bits * bitMonomial bits z

theorem evaluateBits_eq_filtered {ι : Type*} [Fintype ι] [DecidableEq ι]
    (coefficients : (ι → Fin 2) → ℂ) (z : ι → ℂ) :
    evaluateBits coefficients z =
      ∑ bits : ι → Fin 2, coefficients bits *
        (Finset.univ.filter fun i => bits i = 1).prod z := by
  simp only [evaluateBits, bitMonomial, Finset.prod_filter]

/-- Zero-freeness on the open polydisk with the indicated coordinate radii. -/
def bitStable {ι : Type*} [Fintype ι] [DecidableEq ι] (radii : ι → ℝ)
    (coefficients : (ι → Fin 2) → ℂ) : Prop :=
  ∀ z : ι → ℂ, (∀ i, ‖z i‖ < radii i) → evaluateBits coefficients z ≠ 0

/-- Fix the two distinguished occupation bits and retain all other coefficients. -/
def pairSlice {ι : Type*} (coefficients : (Fin 2 ⊕ ι → Fin 2) → ℂ)
    (i j : Fin 2) (tail : ι → Fin 2) : ℂ :=
  coefficients (Sum.elim ![i, j] tail)

/-- Contract the distinguished pair by summing over its two equal occupations. -/
def contractPair {ι : Type*} (coefficients : (Fin 2 ⊕ ι → Fin 2) → ℂ)
    (tail : ι → Fin 2) : ℂ :=
  pairSlice coefficients 0 0 tail + pairSlice coefficients 1 1 tail

private def splitBits (ι : Type*) :
    (Fin 2 ⊕ ι → Fin 2) ≃ (Fin 2 × Fin 2) × (ι → Fin 2) :=
  (Equiv.sumArrowEquivProdArrow (Fin 2) ι (Fin 2)).trans
    (Equiv.prodCongr (finTwoArrowEquiv (Fin 2)) (Equiv.refl _))

private theorem pair_monomial {ι : Type*} [Fintype ι]
    (i j : Fin 2) (tail : ι → Fin 2) (u v : ℂ) (z : ι → ℂ) :
    bitMonomial (Sum.elim ![i, j] tail) (Sum.elim ![u, v] z) =
      ((if i = 1 then u else 1) * (if j = 1 then v else 1)) * bitMonomial tail z := by
  unfold bitMonomial
  rw [Fintype.prod_sum_type, Fin.prod_univ_two]
  simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

theorem evaluateBits_split_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (coefficients : (Fin 2 ⊕ ι → Fin 2) → ℂ) (u v : ℂ) (z : ι → ℂ) :
    evaluateBits coefficients (Sum.elim ![u, v] z) =
      evaluateBits (pairSlice coefficients 0 0) z +
        evaluateBits (pairSlice coefficients 1 0) z * u +
        (evaluateBits (pairSlice coefficients 0 1) z +
          evaluateBits (pairSlice coefficients 1 1) z * u) * v := by
  classical
  calc
    _ = ∑ i : Fin 2, ∑ j : Fin 2, ∑ bits : ι → Fin 2,
          coefficients (Sum.elim ![i, j] bits) *
            bitMonomial (Sum.elim ![i, j] bits) (Sum.elim ![u, v] z) := by
      unfold evaluateBits
      rw [← (splitBits ι).symm.sum_comp
        (fun bits => coefficients bits * bitMonomial bits (Sum.elim ![u, v] z))]
      simp only [Fintype.sum_prod_type]
      rfl
    _ = ∑ i : Fin 2, ∑ j : Fin 2, evaluateBits (pairSlice coefficients i j) z *
          ((if i = 1 then u else 1) * (if j = 1 then v else 1)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [evaluateBits, Finset.sum_mul]
      refine Finset.sum_congr rfl fun bits _ => ?_
      rw [pair_monomial, pairSlice]
      ring
    _ = _ := by
      simp [Fin.sum_univ_two]
      ring

theorem evaluateBits_contract_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (coefficients : (Fin 2 ⊕ ι → Fin 2) → ℂ) (z : ι → ℂ) :
    evaluateBits (contractPair coefficients) z =
      evaluateBits (pairSlice coefficients 0 0) z +
        evaluateBits (pairSlice coefficients 1 1) z := by
  simp only [evaluateBits, contractPair, add_mul, Finset.sum_add_distrib]

/-- Contract the distinguished pair while keeping the spectator radii. -/
theorem bitStable_contractPair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {coefficients : (Fin 2 ⊕ ι → Fin 2) → ℂ} {r s : ℝ} {radii : ι → ℝ}
    (hr : 0 < r) (hs : 0 < s) (hrs : 1 < r * s)
    (h : bitStable (Sum.elim ![r, s] radii) coefficients) :
    bitStable radii (contractPair coefficients) := by
  intro z hz
  rw [evaluateBits_contract_pair]
  refine bivariate_contract_ne_zero
    (evaluateBits (pairSlice coefficients 0 0) z)
    (evaluateBits (pairSlice coefficients 1 0) z)
    (evaluateBits (pairSlice coefficients 0 1) z)
    (evaluateBits (pairSlice coefficients 1 1) z) hr hs hrs ?_
  intro u hu v hv
  rw [← evaluateBits_split_pair coefficients u v z]
  apply h (Sum.elim ![u, v] z)
  intro i
  cases i with
  | inl i =>
      change ‖![u, v] i‖ < ![r, s] i
      have hpair : ∀ j : Fin 2, ‖![u, v] j‖ < ![r, s] j :=
        Fin.forall_fin_two.mpr ⟨hu, hv⟩
      exact hpair i
  | inr i => exact hz i

end LeeYang6920
