import FrozenEdgeKernel
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix

open Filter
open scoped Topology ComplexConjugate

namespace LeeYang6920

private abbrev GateMatrix (n : ℕ) := Matrix (Occupation n) (Occupation n) ℂ

private theorem bitStable_gate_one (n : ℕ) :
    bitStable (fun _ => 1) (kernelCoefficients (1 : GateMatrix n)) := by
  have he : diagonalBitMatrix (fun _ : Fin n => (1 : ℂ)) = (1 : GateMatrix n) := by
    apply Matrix.ext
    intro row col
    simp [diagonalBitMatrix, Matrix.one_apply]
  rw [← he]
  exact bitStable_diagonalBitMatrix _ (fun _ => norm_one.le)

private theorem bitStable_gate_list_prod {n : ℕ} (L : List (GateMatrix n))
    (h : ∀ A ∈ L, IsUnit A ∧ bitStable (fun _ => 1) (kernelCoefficients A)) :
    bitStable (fun _ => 1) (kernelCoefficients L.prod) := by
  induction L with
  | nil => exact bitStable_gate_one n
  | cons A L ih =>
      have hA := h A List.mem_cons_self
      have hL : ∀ B ∈ L, IsUnit B ∧ bitStable (fun _ => 1) (kernelCoefficients B) :=
        fun B hB => h B (List.mem_cons_of_mem A hB)
      have hu := hA.1.mul (List.prod_isUnit (fun B hB => (hL B hB).1))
      have hn : A * L.prod ≠ 0 := fun he => not_isUnit_zero (he ▸ hu)
      rw [List.prod_cons]
      exact bitStable_kernelCoefficients_mul A L.prod hA.2 (ih hL) hn

private theorem bitStable_gate_pow {n : ℕ} (A : GateMatrix n) (hu : IsUnit A)
    (h : bitStable (fun _ => 1) (kernelCoefficients A)) (m : ℕ) :
    bitStable (fun _ => 1) (kernelCoefficients (A ^ m)) := by
  rw [← List.prod_replicate]
  apply bitStable_gate_list_prod
  intro B hB
  have he : B = A := (List.mem_replicate.mp hB).2
  exact he.symm ▸ ⟨hu, h⟩

/-- Each frozen edge occurs once, with the smaller endpoint first. -/
noncomputable def frozenOrderedEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
    Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun pq => pq.1 < pq.2 ∧ G.Adj pq.1 pq.2

theorem mem_frozenOrderedEdges {n : ℕ} (G : SimpleGraph (Fin n)) (pq : Fin n × Fin n) :
    pq ∈ frozenOrderedEdges G ↔ pq.1 < pq.2 ∧ G.Adj pq.1 pq.2 := by
  classical
  simp [frozenOrderedEdges]

private noncomputable def phaseEdgeFactor {n : ℕ} (pq : Fin n × Fin n)
    (s : ℝ) (θ : Fin n → Fin n → ℝ) (t : ℝ) : GateMatrix n :=
  edgeWithSpectators pq.1 pq.2 (phaseEulerTwoSite t s (θ pq.1 pq.2))

/-- Fix one order of the edges and append the single-site damping factors in site order. -/
noncomputable def frozenGateFactors {n : ℕ} (G : SimpleGraph (Fin n))
    (s : ℝ) (θ : Fin n → Fin n → ℝ) (rate : Fin n → ℂ) (t : ℝ) : List (GateMatrix n) :=
  ((frozenOrderedEdges G).toList.map fun pq => phaseEdgeFactor pq s θ t) ++
    ((List.finRange n).map fun p => oneSiteDamping p t (rate p))

noncomputable def frozenGateProduct {n : ℕ} (G : SimpleGraph (Fin n))
    (s : ℝ) (θ : Fin n → Fin n → ℝ) (rate : Fin n → ℂ) (t : ℝ) : GateMatrix n :=
  (frozenGateFactors G s θ rate t).prod

private theorem phaseEulerTwoSite_zero (s θ : ℝ) :
    phaseEulerTwoSite 0 s θ = 1 := by
  apply Matrix.ext
  intro row col
  have he : (row 0 = col 0 ∧ row 1 = col 1) ↔ row = col := by
    constructor
    · intro h
      exact (finTwoArrowEquiv (Fin 2)).injective (Prod.ext h.1 h.2)
    · rintro rfl
      exact ⟨rfl, rfl⟩
  simp [phaseEulerTwoSite, eulerTwoSiteMatrix, Matrix.of_apply, Matrix.one_apply, he]

private theorem phaseEdgeFactor_zero {n : ℕ} (pq : Fin n × Fin n)
    (s : ℝ) (θ : Fin n → Fin n → ℝ) : phaseEdgeFactor pq s θ 0 = 1 := by
  unfold phaseEdgeFactor
  rw [phaseEulerTwoSite_zero]
  apply Matrix.ext
  intro row col
  simp only [edgeWithSpectators, Matrix.of_apply, Matrix.one_apply]
  by_cases hs : ∀ i : Fin n, i ≠ pq.1 → i ≠ pq.2 → row i = col i
  · rw [ite_eq_left hs]
    have he : (![row pq.1, row pq.2] : Occupation 2) = ![col pq.1, col pq.2] ↔ row = col := by
      constructor
      · intro h
        have hp : row pq.1 = col pq.1 := congrFun h (0 : Fin 2)
        have hq : row pq.2 = col pq.2 := congrFun h (1 : Fin 2)
        funext i
        by_cases hip : i = pq.1
        · exact hip.symm ▸ hp
        · by_cases hiq : i = pq.2
          · exact hiq.symm ▸ hq
          · exact hs i hip hiq
      · rintro rfl
        rfl
    simp only [he]
  · have hne : row ≠ col := fun he => hs (by subst col; intros; rfl)
    simp only [ite_eq_right hs, ite_eq_right hne]

private theorem continuous_phaseEdgeFactor {n : ℕ} (pq : Fin n × Fin n) (s : ℝ)
    (θ : Fin n → Fin n → ℝ) : Continuous (phaseEdgeFactor pq s θ) := by
  apply continuous_matrix
  intro row col
  have hphase : Continuous (fun t : ℝ =>
      ((↑(t * s) : ℂ) * Complex.exp ((θ pq.1 pq.2 : ℂ) * Complex.I))) := by fun_prop
  have hconj : Continuous (fun t : ℝ =>
      conj ((↑(t * s) : ℂ) * Complex.exp ((θ pq.1 pq.2 : ℂ) * Complex.I))) :=
    Complex.continuous_conj.comp hphase
  simp only [phaseEdgeFactor, edgeWithSpectators, Matrix.of_apply]
  by_cases hspec : ∀ i : Fin n, i ≠ pq.1 → i ≠ pq.2 → row i = col i
  · simp only [ite_eq_left hspec, phaseEulerTwoSite, eulerTwoSiteMatrix, Matrix.of_apply]
    apply Continuous.add
    · apply Continuous.add
      · split_ifs <;> fun_prop
      · split_ifs <;> first | exact hphase | exact continuous_const
    · split_ifs <;> first | exact hconj | exact continuous_const
  · simp only [ite_eq_right hspec]
    exact continuous_const

private theorem continuous_oneSiteDamping {n : ℕ} (p : Fin n) (rate : ℂ) :
    Continuous (fun t : ℝ => oneSiteDamping p t rate) := by
  apply continuous_matrix
  intro row col
  simp only [oneSiteDamping_apply]
  split_ifs <;> fun_prop

private theorem eventually_isUnit_at_identity {n : ℕ} {A : ℝ → GateMatrix n}
    (hA : Continuous A) (h0 : A 0 = 1) : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (A t) := by
  have hdet : (A 0).det ≠ 0 := by
    rw [h0, Matrix.det_one]
    exact one_ne_zero
  filter_upwards [hA.matrix_det.continuousAt.eventually_ne hdet] with t ht
  exact (Matrix.isUnit_iff_isUnit_det (A t)).mpr (isUnit_iff_ne_zero.mpr ht)

theorem eventually_frozenGateFactors_isUnit {n : ℕ} (G : SimpleGraph (Fin n))
    (s : ℝ) (θ : Fin n → Fin n → ℝ) (rate : Fin n → ℂ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ A ∈ frozenGateFactors G s θ rate t, IsUnit A := by
  have hedge : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ pq ∈ frozenOrderedEdges G,
      IsUnit (phaseEdgeFactor pq s θ t) := by
    apply (eventually_all_finset (frozenOrderedEdges G)).mpr
    intro pq _
    exact eventually_isUnit_at_identity (continuous_phaseEdgeFactor pq s θ)
      (phaseEdgeFactor_zero pq s θ)
  have hdamp : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ p : Fin n, IsUnit (oneSiteDamping p t (rate p)) := by
    apply eventually_all.mpr
    intro p
    apply eventually_isUnit_at_identity (continuous_oneSiteDamping p (rate p))
    apply Matrix.ext
    intro row col
    simp [oneSiteDamping_apply, Matrix.one_apply]
  filter_upwards [hedge, hdamp] with t he hd A hA
  unfold frozenGateFactors at hA
  rcases List.mem_append.mp hA with hA | hA
  · obtain ⟨pq, hpq, rfl⟩ := List.mem_map.mp hA
    exact he pq (Finset.mem_toList.mp hpq)
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hA
    exact hd p

/-- Stability of one finite step and every positive or zero integer power of it. -/
theorem bitStable_frozenGateProduct_pow {n : ℕ} (G : SimpleGraph (Fin n))
    (s : ℝ) (θ : Fin n → Fin n → ℝ) (rate : Fin n → ℂ) (t : ℝ) (m : ℕ)
    (ht : 0 < t) (hs : 0 ≤ s) (hs₁ : s < 1) (hstep : t * ((1 + s ^ 2) / 4) ≤ 1)
    (hrate : ∀ p, 0 ≤ (rate p).re)
    (hu : ∀ A ∈ frozenGateFactors G s θ rate t, IsUnit A) :
    bitStable (fun _ => 1) (kernelCoefficients (frozenGateProduct G s θ rate t ^ m)) := by
  unfold frozenGateProduct
  apply bitStable_gate_pow _ (List.prod_isUnit hu)
  apply bitStable_gate_list_prod
  intro A hA
  refine ⟨hu A hA, ?_⟩
  unfold frozenGateFactors at hA
  rcases List.mem_append.mp hA with hA | hA
  · obtain ⟨pq, hpq, rfl⟩ := List.mem_map.mp hA
    have he := (mem_frozenOrderedEdges G pq).mp (Finset.mem_toList.mp hpq)
    exact bitStable_phaseEulerEdge he.1.ne ht hs hs₁ hstep
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hA
    exact bitStable_oneSiteDamping p ht.le (hrate p)

/-- Small positive steps in any convergent subdivision eventually have stable powers. -/
theorem eventually_bitStable_frozenGateProduct_pow {n : ℕ} (G : SimpleGraph (Fin n))
    (s : ℝ) (θ : Fin n → Fin n → ℝ) (rate : Fin n → ℂ)
    (hs : 0 ≤ s) (hs₁ : s < 1) (hrate : ∀ p, 0 ≤ (rate p).re)
    (step : ℕ → ℝ) (power : ℕ → ℕ) (hstep : Tendsto step atTop (𝓝 0))
    (hpos : ∀ᶠ m in atTop, 0 < step m) :
    ∀ᶠ m in atTop, bitStable (fun _ => 1)
      (kernelCoefficients (frozenGateProduct G s θ rate (step m) ^ power m)) := by
  have hu := hstep.eventually (eventually_frozenGateFactors_isUnit G s θ rate)
  have hscale : Tendsto (fun m => step m * ((1 + s ^ 2) / 4)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hstep.mul_const ((1 + s ^ 2) / 4)
  have hsmall := hscale.eventually_mem (Iio_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))
  filter_upwards [hu, hsmall, hpos] with m hm hb hp
  exact bitStable_frozenGateProduct_pow G s θ rate _ _ hp hs hs₁
    (le_of_lt (show step m * ((1 + s ^ 2) / 4) < 1 from hb)) hrate hm

end LeeYang6920
