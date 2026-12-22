import FrozenGateProduct
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

open scoped BigOperators ComplexConjugate Matrix.Norms.Operator

namespace LeeYang6920

/-- The undamped edge generator, with the ordered row 11, column 00 phase. -/
noncomputable def frozenEdgeGenerator {n : ℕ} (p q : Fin n) (s θ : ℝ) :
    Matrix (Occupation n) (Occupation n) ℂ :=
  let J := (1 + s ^ 2) / 4
  edgeWithSpectators p q
    (eulerTwoSiteMatrix J (-J) ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))

/-- The number operator at one site. -/
def frozenSiteNumber {n : ℕ} (p : Fin n) : Matrix (Occupation n) (Occupation n) ℂ :=
  Matrix.diagonal fun row => if row p = 1 then 1 else 0

theorem frozenEulerEdge_eq_affine {n : ℕ} (p q : Fin n) (s θ t : ℝ) :
    edgeWithSpectators p q (phaseEulerTwoSite t s θ) =
      1 + t • frozenEdgeGenerator p q s θ := by
  apply Matrix.ext
  intro row col
  have hdiag :
      ((∀ i : Fin n, i ≠ p → i ≠ q → row i = col i) ∧
        (row p = col p ∧ row q = col q)) ↔ row = col := by
    constructor
    · rintro ⟨hs, hp, hq⟩
      funext i
      by_cases hip : i = p
      · subst i
        exact hp
      · by_cases hiq : i = q
        · subst i
          exact hq
        · exact hs i hip hiq
    · rintro rfl
      exact ⟨fun _ _ _ => rfl, rfl, rfl⟩
  simp only [edgeWithSpectators, frozenEdgeGenerator, phaseEulerTwoSite, eulerTwoSiteMatrix,
    Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Complex.real_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases hs : ∀ i : Fin n, i ≠ p → i ≠ q → row i = col i
  · have hsame : (row p = col p ∧ row q = col q) ↔ row = col :=
      ⟨fun h => hdiag.mp ⟨hs, h⟩, fun h => (hdiag.mpr h).2⟩
    simp only [ite_eq_left hs, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one, map_mul, Complex.conj_ofReal]
    let J : ℂ := ((1 + s ^ 2) / 4 : ℝ)
    have hdiagonal :
        (if row p = col p ∧ row q = col q then
          if row p = row q then 1 + (t : ℂ) * J else 1 - (t : ℂ) * J
        else 0) =
        (if row = col then 1 else 0) +
          (t : ℂ) * (if row p = col p ∧ row q = col q then
            if row p = row q then J else -J
          else 0) := by
      by_cases hrow : row = col
      · have hlocal := hsame.mpr hrow
        by_cases hbit : row p = row q
        · simp only [ite_eq_left hlocal, ite_eq_left hrow, ite_eq_left hbit]
        · simp only [ite_eq_left hlocal, ite_eq_left hrow, ite_eq_right hbit]
          ring
      · have hlocal : ¬ (row p = col p ∧ row q = col q) :=
          fun h => hrow (hsame.mp h)
        simp only [ite_eq_right hlocal, ite_eq_right hrow, mul_zero, add_zero]
    have pullScalar (guard : Prop) [Decidable guard] (z : ℂ) :
        (if guard then (t : ℂ) * z else 0) = (t : ℂ) * (if guard then z else 0) :=
      (mul_ite_zero guard (t : ℂ) z).symm
    rw [hdiagonal]
    simp only [J, mul_assoc, pullScalar, mul_add, add_assoc]
    congr
  · have hne : row ≠ col := fun h => hs (hdiag.mpr h).1
    simp only [ite_eq_right hs, ite_eq_right hne, mul_zero, add_zero]

theorem oneSiteDamping_eq_exp {n : ℕ} (p : Fin n) (t : ℝ) (rate : ℂ) :
    oneSiteDamping p t rate = NormedSpace.exp (t • (-(rate • frozenSiteNumber p))) := by
  let d : Occupation n → ℂ := fun row => if row p = 1 then 1 else 0
  change oneSiteDamping p t rate = NormedSpace.exp (t • (-(rate • Matrix.diagonal d)))
  rw [← Matrix.diagonal_smul, Matrix.diagonal_neg, ← Matrix.diagonal_smul, Matrix.exp_diagonal,
    Pi.exp_def]
  apply Matrix.ext
  intro row col
  rw [oneSiteDamping_apply, Matrix.diagonal_apply]
  by_cases hd : row = col
  · simp only [ite_eq_left hd, Pi.smul_apply, Complex.real_smul]
    by_cases hp : row p = 1
    · simp only [d, ite_eq_left hp, smul_eq_mul, mul_one, mul_neg, ← Complex.exp_eq_exp_ℂ]
    · simp only [d, ite_eq_right hp, smul_zero, neg_zero, mul_zero, NormedSpace.exp_zero]
  · simp only [ite_eq_right hd]

theorem hasDerivAt_frozenEulerEdge {n : ℕ} (p q : Fin n) (s θ : ℝ) :
    HasDerivAt (fun t : ℝ => edgeWithSpectators p q (phaseEulerTwoSite t s θ))
      (frozenEdgeGenerator p q s θ) 0 := by
  simp_rw [frozenEulerEdge_eq_affine]
  simpa only [one_smul] using!
    ((hasDerivAt_id' (0 : ℝ)).smul_const (frozenEdgeGenerator p q s θ)).const_add 1

theorem hasDerivAt_oneSiteDamping {n : ℕ} (p : Fin n) (rate : ℂ) :
    HasDerivAt (fun t : ℝ => oneSiteDamping p t rate) (-(rate • frozenSiteNumber p)) 0 := by
  simp_rw [oneSiteDamping_eq_exp]
  simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using!
    hasDerivAt_exp_smul_const (-(rate • frozenSiteNumber p)) (0 : ℝ)

private theorem list_prod_value_and_derivative {ι A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (L : List ι) (F : ι → ℝ → A) (D : ι → A)
    (hzero : ∀ i, F i 0 = 1) (hderiv : ∀ i, HasDerivAt (F i) (D i) 0) :
    (L.map (fun i => F i 0)).prod = 1 ∧
      HasDerivAt (fun t : ℝ => (L.map (fun i => F i t)).prod) (L.map D).sum 0 := by
  induction L with
  | nil =>
      exact ⟨rfl, hasDerivAt_const (0 : ℝ) (1 : A)⟩
  | cons i L ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      refine ⟨?_, ?_⟩
      · rw [hzero i, ih.1, one_mul]
      ·
        change HasDerivAt (F i * (fun t : ℝ => (L.map (fun j => F j t)).prod))
          (D i + (L.map D).sum) 0
        simpa only [hzero i, ih.1, mul_one, one_mul] using (hderiv i).mul ih.2

/-- The derivative of the actual ordered gate product. Edges and sites occur with their frozen
indexing and with the same damping rate as the factors. -/
noncomputable def frozenGateGenerator {n : ℕ} (G : SimpleGraph (Fin n))
    (s : ℝ) (θ : Fin n → Fin n → ℝ) (rate : Fin n → ℂ) :
    Matrix (Occupation n) (Occupation n) ℂ :=
  (∑ pq ∈ frozenOrderedEdges G, frozenEdgeGenerator pq.1 pq.2 s (θ pq.1 pq.2)) +
    ∑ p : Fin n, -(rate p • frozenSiteNumber p)

theorem frozenGateProduct_value_and_derivative {n : ℕ} (G : SimpleGraph (Fin n))
    (s : ℝ) (θ : Fin n → Fin n → ℝ) (rate : Fin n → ℂ) :
    frozenGateProduct G s θ rate 0 = 1 ∧
      HasDerivAt (frozenGateProduct G s θ rate) (frozenGateGenerator G s θ rate) 0 := by
  let edge (pq : Fin n × Fin n) (t : ℝ) :=
    edgeWithSpectators pq.1 pq.2 (phaseEulerTwoSite t s (θ pq.1 pq.2))
  let site (p : Fin n) (t : ℝ) := oneSiteDamping p t (rate p)
  have hEuler := list_prod_value_and_derivative (frozenOrderedEdges G).toList edge
    (fun pq => frozenEdgeGenerator pq.1 pq.2 s (θ pq.1 pq.2))
    (fun pq => by simp [edge, frozenEulerEdge_eq_affine])
    (fun pq => hasDerivAt_frozenEulerEdge pq.1 pq.2 s (θ pq.1 pq.2))
  have hDamp := list_prod_value_and_derivative (List.finRange n) site
    (fun p => -(rate p • frozenSiteNumber p))
    (fun p => by simp [site, oneSiteDamping_eq_exp, NormedSpace.exp_zero])
    (fun p => hasDerivAt_oneSiteDamping p (rate p))
  have hprod : frozenGateProduct G s θ rate =
      (fun t => ((frozenOrderedEdges G).toList.map (fun pq => edge pq t)).prod) *
        (fun t => ((List.finRange n).map (fun p => site p t)).prod) := by
    funext t
    change ((((frozenOrderedEdges G).toList.map (fun pq => edge pq t)) ++
      ((List.finRange n).map (fun p => site p t))).prod) = _
    exact List.prod_append
  rw [hprod]
  refine ⟨by simp only [Pi.mul_apply, hEuler.1, hDamp.1, one_mul], ?_⟩
  simpa only [hEuler.1, hDamp.1, mul_one, one_mul, frozenGateGenerator,
    Finset.sum_map_toList, ← Fin.sum_univ_def] using! hEuler.2.mul hDamp.2

end LeeYang6920
