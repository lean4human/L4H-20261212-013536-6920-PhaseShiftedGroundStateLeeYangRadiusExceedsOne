import FrozenPhysicalGenerator

open Filter
open scoped BigOperators Matrix.Norms.Operator Topology

namespace LeeYang6920

private abbrev OccupationMatrix (n : ℕ) := Matrix (Occupation n) (Occupation n) ℂ

/-- Edge generators followed by site damping generators in the frozen factor order. -/
private noncomputable def orderedGateGenerators {n : ℕ} (G : SimpleGraph (Fin n))
    (s : ℝ) (θ : Fin n → Fin n → ℝ) (rate : Fin n → ℂ) : List (OccupationMatrix n) :=
  ((frozenOrderedEdges G).toList.map fun e => frozenEdgeGenerator e.1 e.2 s (θ e.1 e.2)) ++
    ((List.finRange n).map fun p => -(rate p • frozenSiteNumber p))

private theorem orderedGateGenerators_sum {n : ℕ} (G : SimpleGraph (Fin n))
    (s : ℝ) (θ : Fin n → Fin n → ℝ) (rate : Fin n → ℂ) :
    (orderedGateGenerators G s θ rate).sum = frozenGateGenerator G s θ rate := by
  simp only [orderedGateGenerators, List.sum_append, frozenGateGenerator,
    Finset.sum_map_toList, ← Fin.sum_univ_def]

/-- The exact exponential half steps in frozen order and then in reverse order. -/
noncomputable def frozenStrangStep {n : ℕ} (G : SimpleGraph (Fin n))
    (s : ℝ) (θ : Fin n → Fin n → ℝ) (rate : Fin n → ℂ) (t : ℝ) : OccupationMatrix n :=
  let L := orderedGateGenerators G s θ rate
  ((L ++ L.reverse).map fun A => NormedSpace.exp (t • ((1 / 2 : ℝ) • A))).prod

private theorem expList_value_and_derivative {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (L : List A) :
    (L.map (fun X => NormedSpace.exp ((0 : ℝ) • ((1 / 2 : ℝ) • X)))).prod = 1 ∧
      HasDerivAt (fun t : ℝ => (L.map fun X => NormedSpace.exp (t • ((1 / 2 : ℝ) • X))).prod)
        ((1 / 2 : ℝ) • L.sum) 0 := by
  induction L with
  | nil =>
      refine ⟨rfl, ?_⟩
      simpa only [List.map_nil, List.prod_nil, List.sum_nil, smul_zero] using
        hasDerivAt_const (0 : ℝ) (1 : A)
  | cons X L ih =>
      let E : ℝ → A := fun t => NormedSpace.exp (t • ((1 / 2 : ℝ) • X))
      have hE0 : E 0 = 1 := by
        simp only [E, zero_smul, NormedSpace.exp_zero]
      have hE : HasDerivAt E ((1 / 2 : ℝ) • X) 0 := by
        simpa only [E, zero_smul, NormedSpace.exp_zero, one_mul] using
          hasDerivAt_exp_smul_const ((1 / 2 : ℝ) • X) (0 : ℝ)
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      refine ⟨?_, ?_⟩
      · change E 0 * _ = 1
        rw [hE0, ih.1, one_mul]
      · change HasDerivAt
          (E * fun t : ℝ => (L.map fun Y => NormedSpace.exp (t • ((1 / 2 : ℝ) • Y))).prod)
          ((1 / 2 : ℝ) • (X + L.sum)) 0
        simpa only [smul_add, hE0, ih.1, mul_one, one_mul] using hE.mul ih.2

theorem frozenStrangStep_value_and_derivative {n : ℕ} (G : SimpleGraph (Fin n))
    (s : ℝ) (θ : Fin n → Fin n → ℝ) (rate : Fin n → ℂ) :
    frozenStrangStep G s θ rate 0 = 1 ∧
      HasDerivAt (frozenStrangStep G s θ rate) (frozenGateGenerator G s θ rate) 0 := by
  let L := orderedGateGenerators G s θ rate
  have hhalf (A : OccupationMatrix n) : (1 / 2 : ℝ) • (A + A) = A := by
    rw [smul_add, ← add_smul, add_halves, one_smul]
  simpa only [frozenStrangStep, L, List.sum_append, List.sum_reverse, hhalf,
    orderedGateGenerators_sum] using! expList_value_and_derivative (L ++ L.reverse)

theorem tendsto_frozenStrangStep_pow_physical {n : ℕ} (G : SimpleGraph (Fin n))
    (s : ℝ) (θ : Fin n → Fin n → ℝ) (damping : ℂ) (T : ℝ) :
    Tendsto (fun m : ℕ => frozenStrangStep G s θ (physicalSiteRate G s damping)
        (T / ((m + 1 : ℕ) : ℝ)) ^ (m + 1)) atTop
      (𝓝 (NormedSpace.exp (T • physicalEvolutionGenerator G s θ damping))) := by
  obtain ⟨hzero, hderiv⟩ :=
    frozenStrangStep_value_and_derivative G s θ (physicalSiteRate G s damping)
  rw [frozenGateGenerator_eq_physicalEvolutionGenerator] at hderiv
  simpa using! tendsto_euler_pow_of_hasDerivAt hzero hderiv T

/-- At the physical threshold the scalar normalization recovers the frozen Gibbs operator. -/
theorem physicalEvolution_at_threshold {n : ℕ} (G : SimpleGraph (Fin n))
    (s : ℝ) (θ : Fin n → Fin n → ℝ) (T : ℝ) :
    (Real.exp (T * physicalShift G s) : ℂ) •
      NormedSpace.exp
        (T • physicalEvolutionGenerator G s θ (physicalDampingThreshold G s : ℂ)) =
      NormedSpace.exp ((-T) • physicalHamiltonian G s θ) := by
  let A := T • physicalEvolutionGenerator G s θ (physicalDampingThreshold G s : ℂ)
  let c := T * physicalShift G s
  have hshift : T • ((physicalShift G s : ℂ) • (1 : OccupationMatrix n)) =
      (T * physicalShift G s) • (1 : OccupationMatrix n) := by
    calc
      _ = T • (physicalShift G s • (1 : OccupationMatrix n)) :=
        congrArg (fun M : OccupationMatrix n => T • M)
          (RCLike.real_smul_eq_coe_smul (K := ℂ) (physicalShift G s)
            (1 : OccupationMatrix n)).symm
      _ = _ := smul_smul _ _ _
  have hgen : (-T) • physicalHamiltonian G s θ = algebraMap ℝ (OccupationMatrix n) c + A := by
    dsimp only [A, c]
    rw [physicalEvolutionGenerator_at_threshold, Algebra.algebraMap_eq_smul_one,
      smul_sub, smul_neg, neg_smul, hshift]
    abel
  change (Real.exp c : ℂ) • NormedSpace.exp A = _
  calc
    _ = algebraMap ℝ (OccupationMatrix n) (Real.exp c) * NormedSpace.exp A := by
      calc
        _ = Real.exp c • NormedSpace.exp A :=
          (RCLike.real_smul_eq_coe_smul (K := ℂ) (Real.exp c) (NormedSpace.exp A)).symm
        _ = _ := Algebra.smul_def _ _
    _ = _ := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.algebraMap_exp_comm]
      simpa only [hgen] using!
        (NormedSpace.exp_add_of_commute
          (Algebra.commute_algebraMap_left c A)).symm

theorem tendsto_frozenStrangStep_pow_gibbs {n : ℕ} (G : SimpleGraph (Fin n))
    (s : ℝ) (θ : Fin n → Fin n → ℝ) (T : ℝ) :
    Tendsto (fun m : ℕ => (Real.exp (T * physicalShift G s) : ℂ) •
      frozenStrangStep G s θ (physicalSiteRate G s (physicalDampingThreshold G s : ℂ))
        (T / ((m + 1 : ℕ) : ℝ)) ^ (m + 1)) atTop
      (𝓝 (NormedSpace.exp ((-T) • physicalHamiltonian G s θ))) := by
  rw [← physicalEvolution_at_threshold]
  exact Tendsto.const_smul
    (tendsto_frozenStrangStep_pow_physical G s θ (physicalDampingThreshold G s : ℂ) T)
    (Real.exp (T * physicalShift G s) : ℂ)

end LeeYang6920
