import FrozenGateDerivative
import NormedEulerLimit
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.LapMatrix

open Filter
open scoped BigOperators Classical ComplexConjugate Matrix.Norms.Operator Topology

namespace LeeYang6920

private abbrev OccupationMatrix (n : ℕ) := Matrix (Occupation n) (Occupation n) ℂ

/-- The frozen local entry with the output occupation first. -/
noncomputable def physicalEdgeEntry {n : ℕ} (p q : Fin n) (z : ℂ) (y x : Occupation n) : ℂ :=
  if ∀ k : Fin n, k ≠ p → k ≠ q → y k = x k then
    (if x p = 0 ∧ x q = 0 ∧ y p = 0 ∧ y q = 0 then 1 else 0) +
    (if x p = 0 ∧ x q = 0 ∧ y p = 1 ∧ y q = 1 then z else 0) +
    (if x p = 1 ∧ x q = 1 ∧ y p = 0 ∧ y q = 0 then conj z else 0) +
    (if x p = 1 ∧ x q = 1 ∧ y p = 1 ∧ y q = 1 then (Complex.normSq z : ℂ) else 0)
  else 0

/-- The matrix with the literal frozen sum as its entries. -/
noncomputable def physicalHamiltonian {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℝ)
    (θ : Fin n → Fin n → ℝ) : OccupationMatrix n :=
  Matrix.of fun y x => -(∑ p : Fin n, ∑ q : Fin n,
    if p < q ∧ G.Adj p q then
      physicalEdgeEntry p q ((s : ℂ) * Complex.exp ((θ p q : ℂ) * Complex.I)) y x
    else 0)

theorem physicalHamiltonian_apply {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℝ)
    (θ : Fin n → Fin n → ℝ) (y x : Occupation n) :
    physicalHamiltonian G s θ y x =
      -(∑ p : Fin n, ∑ q : Fin n, if p < q ∧ G.Adj p q then
        physicalEdgeEntry p q ((s : ℂ) * Complex.exp ((θ p q : ℂ) * Complex.I)) y x
      else 0) := rfl

noncomputable def physicalField (s : ℝ) : ℝ := (1 - s ^ 2) / 4

noncomputable def physicalShift {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℝ) : ℝ :=
  (frozenOrderedEdges G).card * ((1 + s ^ 2) / 4) +
    physicalField s * ∑ p : Fin n, (G.degree p : ℝ)

/-- Mathlib gives the empty graph minimum degree zero. -/
noncomputable def physicalDampingThreshold {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℝ) : ℝ :=
  2 * physicalField s * G.minDegree

noncomputable def physicalSiteRate {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℝ)
    (damping : ℂ) (p : Fin n) : ℂ :=
  ((2 * physicalField s * G.degree p - physicalDampingThreshold G s : ℝ) : ℂ) + damping

noncomputable def physicalNumber {n : ℕ} : OccupationMatrix n :=
  ∑ p : Fin n, frozenSiteNumber p

noncomputable def physicalEvolutionGenerator {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℝ)
    (θ : Fin n → Fin n → ℝ) (damping : ℂ) : OccupationMatrix n :=
  -physicalHamiltonian G s θ - (physicalShift G s : ℂ) • (1 : OccupationMatrix n) +
    ((physicalDampingThreshold G s : ℂ) - damping) • physicalNumber

private theorem physicalEdge_decomposition {n : ℕ} (p q : Fin n) (s θ : ℝ) :
    Matrix.of (physicalEdgeEntry p q ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
      (((1 + s ^ 2) / 4 : ℝ) : ℂ) • (1 : OccupationMatrix n) +
      frozenEdgeGenerator p q s θ +
      (physicalField s : ℂ) •
        ((1 - (2 : ℂ) • frozenSiteNumber p) + (1 - (2 : ℂ) • frozenSiteNumber q)) := by
  have hnorm : Complex.normSq ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = s ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  apply Matrix.ext
  intro y x
  simp only [physicalEdgeEntry, frozenEdgeGenerator, edgeWithSpectators, eulerTwoSiteMatrix,
    frozenSiteNumber, physicalField, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul, hnorm, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_one]
  by_cases hxy : y = x
  · subst x
    have hp : y p = 0 ∨ y p = 1 := by
      have h := (y p).isLt
      omega
    have hq : y q = 0 ∨ y q = 1 := by
      have h := (y q).isLt
      omega
    rcases hp with hp | hp <;> rcases hq with hq | hq
    all_goals simp [hp, hq]
    all_goals ring_nf
    all_goals simp
  · by_cases hs : ∀ k : Fin n, k ≠ p → k ≠ q → y k = x k
    · have hlocal : ¬(y p = x p ∧ y q = x q) := by
        intro h
        apply hxy
        funext k
        by_cases hkp : k = p
        · subst k
          exact h.1
        by_cases hkq : k = q
        · subst k
          exact h.2
        exact hs k hkp hkq
      have h00 : ¬(x p = 0 ∧ x q = 0 ∧ y p = 0 ∧ y q = 0) :=
        fun h => hlocal ⟨h.2.2.1.trans h.1.symm, h.2.2.2.trans h.2.1.symm⟩
      have h11 : ¬(x p = 1 ∧ x q = 1 ∧ y p = 1 ∧ y q = 1) :=
        fun h => hlocal ⟨h.2.2.1.trans h.1.symm, h.2.2.2.trans h.2.1.symm⟩
      have hraise :
          (x p = 0 ∧ x q = 0 ∧ y p = 1 ∧ y q = 1) =
            (y p = 1 ∧ y q = 1 ∧ x p = 0 ∧ x q = 0) := by ac_rfl
      have hlower :
          (x p = 1 ∧ x q = 1 ∧ y p = 0 ∧ y q = 0) =
            (y p = 0 ∧ y q = 0 ∧ x p = 1 ∧ x q = 1) := by ac_rfl
      simp only [ite_eq_left hs, ite_eq_right hxy,
        ite_eq_right h00, ite_eq_right h11, hraise, hlower, mul_zero, sub_zero, add_zero,
        zero_add]
      by_cases hp : y p = x p
      · have hq : ¬ y q = x q := fun h => hlocal ⟨hp, h⟩
        simp [hp, hq]
      · simp [hp]
        congr
    · simp only [ite_eq_right hs, ite_eq_right hxy, mul_zero, sub_zero, add_zero]

private theorem physicalHamiltonian_eq_ordered_sum {n : ℕ} (G : SimpleGraph (Fin n))
    (s : ℝ) (θ : Fin n → Fin n → ℝ) :
    -physicalHamiltonian G s θ =
      ∑ e ∈ frozenOrderedEdges G,
        Matrix.of (physicalEdgeEntry e.1 e.2 ((s : ℂ) * Complex.exp ((θ e.1 e.2 : ℂ) * Complex.I))) := by
  apply Matrix.ext
  intro y x
  simp only [physicalHamiltonian, Matrix.neg_apply, Matrix.of_apply, neg_neg, Matrix.sum_apply]
  unfold frozenOrderedEdges
  rw [Finset.sum_filter, Fintype.sum_prod_type]

/-- Each incident ordered edge contributes once, at whichever endpoint equals the vertex. -/
private theorem sum_edge_endpoints {n : ℕ} (G : SimpleGraph (Fin n))
    (A : Fin n → OccupationMatrix n) :
    (∑ e ∈ frozenOrderedEdges G, (A e.1 + A e.2)) =
      ∑ p : Fin n, (G.degree p : ℂ) • A p := by
  unfold frozenOrderedEdges
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hsplit (p q : Fin n) :
      (if p < q ∧ G.Adj p q then A p + A q else 0) =
        (if p < q ∧ G.Adj p q then A p else 0) +
        (if p < q ∧ G.Adj p q then A q else 0) := by
    by_cases h : p < q ∧ G.Adj p q
    · simp [h]
    · simp [h]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun p q : Fin n =>
    if p < q ∧ G.Adj p q then A q else 0)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  have hentry (q : Fin n) :
      (if p < q ∧ G.Adj p q then A p else 0) +
        (if q < p ∧ G.Adj q p then A p else 0) =
      (if G.Adj p q then (1 : ℂ) else 0) • A p := by
    by_cases h : G.Adj p q
    · rcases lt_or_gt_of_ne h.ne with hpq | hqp
      · simp [h, h.symm, hpq, not_lt_of_ge hpq.le]
      · simp [h, h.symm, hqp, not_lt_of_ge hqp.le]
    · have h' : ¬ G.Adj q p := fun hqp => h hqp.symm
      simp [h, h']
  simp only [hentry, ← Finset.sum_smul, ← G.degree_eq_sum_if_adj]

theorem frozenGateGenerator_eq_physicalEvolutionGenerator {n : ℕ} (G : SimpleGraph (Fin n))
    (s : ℝ) (θ : Fin n → Fin n → ℝ) (damping : ℂ) :
    frozenGateGenerator G s θ (physicalSiteRate G s damping) =
      physicalEvolutionGenerator G s θ damping := by
  let I : OccupationMatrix n := 1
  let f : ℂ := physicalField s
  let J : ℂ := ((1 + s ^ 2) / 4 : ℝ)
  let μ : ℂ := physicalDampingThreshold G s
  let B := ∑ e ∈ frozenOrderedEdges G, frozenEdgeGenerator e.1 e.2 s (θ e.1 e.2)
  have hconstant :
      (physicalShift G s : ℂ) • I =
        ((frozenOrderedEdges G).card : ℂ) • (J • I) +
          f • ∑ p : Fin n, (G.degree p : ℂ) • I := by
    rw [← Finset.sum_smul]
    simp only [physicalShift, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_sum, add_smul, smul_smul, J, f]
  have hfield :
      f • (∑ p : Fin n, (G.degree p : ℂ) • (I - (2 : ℂ) • frozenSiteNumber p)) =
        f • (∑ p : Fin n, (G.degree p : ℂ) • I) -
          ∑ p : Fin n, (((2 * physicalField s * G.degree p : ℝ) : ℂ) • frozenSiteNumber p) := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hcoeff : f * (G.degree p : ℂ) * 2 =
        ((2 * physicalField s * G.degree p : ℝ) : ℂ) := by
      simp only [f, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
      ring
    simp only [smul_sub, smul_smul, ← mul_assoc, hcoeff]
  have hfieldEdges :
      (∑ e ∈ frozenOrderedEdges G,
        f • ((I - (2 : ℂ) • frozenSiteNumber e.1) + (I - (2 : ℂ) • frozenSiteNumber e.2))) =
        f • ∑ p : Fin n, (G.degree p : ℂ) • (I - (2 : ℂ) • frozenSiteNumber p) := by
    rw [← sum_edge_endpoints G (fun p => I - (2 : ℂ) • frozenSiteNumber p)]
    rw [Finset.smul_sum]
  have hHam :
      -physicalHamiltonian G s θ =
        (physicalShift G s : ℂ) • I + B -
          ∑ p : Fin n, (((2 * physicalField s * G.degree p : ℝ) : ℂ) • frozenSiteNumber p) := by
    rw [physicalHamiltonian_eq_ordered_sum]
    simp_rw [physicalEdge_decomposition]
    change (∑ e ∈ frozenOrderedEdges G, ((J • I +
        frozenEdgeGenerator e.1 e.2 s (θ e.1 e.2)) +
        f • ((I - (2 : ℂ) • frozenSiteNumber e.1) +
          (I - (2 : ℂ) • frozenSiteNumber e.2)))) = _
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hfieldEdges, hfield,
      Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, hconstant]
    change ((frozenOrderedEdges G).card : ℂ) • (J • I) + B +
        (f • (∑ p : Fin n, (G.degree p : ℂ) • I) -
          ∑ p : Fin n, (((2 * physicalField s * G.degree p : ℝ) : ℂ) • frozenSiteNumber p)) =
      (((frozenOrderedEdges G).card : ℂ) • (J • I) +
        f • (∑ p : Fin n, (G.degree p : ℂ) • I)) + B -
          ∑ p : Fin n, (((2 * physicalField s * G.degree p : ℝ) : ℂ) • frozenSiteNumber p)
    abel
  have hrate :
      (∑ p : Fin n, -(physicalSiteRate G s damping p • frozenSiteNumber p)) =
        (μ - damping) • physicalNumber -
          ∑ p : Fin n, (((2 * physicalField s * G.degree p : ℝ) : ℂ) • frozenSiteNumber p) := by
    rw [physicalNumber, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [physicalSiteRate, μ, Complex.ofReal_sub, add_smul, sub_smul]
    abel
  rw [frozenGateGenerator, hrate, physicalEvolutionGenerator, hHam]
  change B + ((μ - damping) • physicalNumber - _) = _ - (physicalShift G s : ℂ) • I + _
  abel

theorem physicalSiteRate_re_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℝ)
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (damping : ℂ) (hrateNonneg : 0 ≤ damping.re) (p : Fin n) :
    0 ≤ (physicalSiteRate G s damping p).re := by
  have hf : 0 ≤ physicalField s := by
    unfold physicalField
    have hsq : s ^ 2 ≤ 1 := by nlinarith [mul_nonneg hs (sub_nonneg.mpr hs₁)]
    linarith
  have hd : (G.minDegree : ℝ) ≤ G.degree p := by
    exact_mod_cast G.minDegree_le_degree p
  simp only [physicalSiteRate, Complex.add_re, Complex.ofReal_re, physicalDampingThreshold]
  exact add_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hd (mul_nonneg (by norm_num) hf))) hrateNonneg

theorem physicalDampingThreshold_pos {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (hG : G.Connected) (s : ℝ) (hs : 0 ≤ s) (hs₁ : s < 1) :
    0 < physicalDampingThreshold G s := by
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨1, by omega⟩
  have huv : u ≠ v := by intro h; have := congrArg Fin.val h; simp [u, v] at this
  let _ : Nonempty (Fin n) := ⟨u⟩
  have hd (p : Fin n) : 1 ≤ G.degree p := by
    by_cases hp : p = u
    · subst p
      exact (hG u v).degree_pos_left huv
    · exact (hG p u).degree_pos_left hp
  have hmin : 0 < (G.minDegree : ℝ) := by
    exact_mod_cast G.le_minDegree_of_forall_le_degree 1 hd
  have hf : 0 < physicalField s := by
    have hsq : s ^ 2 < 1 := by
      simpa only [one_pow] using (sq_lt_sq₀ hs zero_le_one).2 hs₁
    exact div_pos (sub_pos.mpr hsq) (by norm_num)
  unfold physicalDampingThreshold
  positivity

theorem physicalDampingThreshold_eq_zero_of_minDegree_eq_zero {n : ℕ}
    (G : SimpleGraph (Fin n)) (s : ℝ) (hmin : G.minDegree = 0) :
    physicalDampingThreshold G s = 0 := by
  simp [physicalDampingThreshold, hmin]

theorem physicalSiteRate_at_threshold {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℝ)
    (p : Fin n) :
    physicalSiteRate G s (physicalDampingThreshold G s : ℂ) p =
      ((2 * physicalField s * G.degree p : ℝ) : ℂ) := by
  rw [physicalSiteRate, ← Complex.ofReal_add, sub_add_cancel]

theorem physicalEvolutionGenerator_at_threshold {n : ℕ} (G : SimpleGraph (Fin n))
    (s : ℝ) (θ : Fin n → Fin n → ℝ) :
    physicalEvolutionGenerator G s θ (physicalDampingThreshold G s : ℂ) =
      -physicalHamiltonian G s θ - (physicalShift G s : ℂ) • (1 : OccupationMatrix n) := by
  simp [physicalEvolutionGenerator]

theorem tendsto_frozenGateProduct_pow_physical {n : ℕ} (G : SimpleGraph (Fin n))
    (s : ℝ) (θ : Fin n → Fin n → ℝ) (damping : ℂ) (T : ℝ) :
    Tendsto (fun m : ℕ => frozenGateProduct G s θ (physicalSiteRate G s damping)
        (T / ((m + 1 : ℕ) : ℝ)) ^ (m + 1)) atTop
      (𝓝 (NormedSpace.exp (T • physicalEvolutionGenerator G s θ damping))) := by
  obtain ⟨hzero, hderiv⟩ :=
    frozenGateProduct_value_and_derivative G s θ (physicalSiteRate G s damping)
  rw [frozenGateGenerator_eq_physicalEvolutionGenerator] at hderiv
  simpa using! tendsto_euler_pow_of_hasDerivAt hzero hderiv T

end LeeYang6920
