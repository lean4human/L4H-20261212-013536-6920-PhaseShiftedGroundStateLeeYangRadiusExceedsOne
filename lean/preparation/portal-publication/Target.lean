import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    ∀ n : ℕ, 2 ≤ n →
    ∀ G : SimpleGraph (Fin n), G.Connected →
    ∀ s : ℝ, 0 ≤ s → s < 1 →
    ∀ θ : Fin n → Fin n → ℝ,
      (∀ p q : Fin n, p < q → G.Adj p q → 0 ≤ θ p q ∧ θ p q < 2 * Real.pi) →
      let localEntry (p q : Fin n) (z : ℂ) (y x : Fin n → Fin 2) : ℂ :=
        if ∀ k : Fin n, k ≠ p → k ≠ q → y k = x k then
          (if x p = 0 ∧ x q = 0 ∧ y p = 0 ∧ y q = 0 then 1 else 0) +
          (if x p = 0 ∧ x q = 0 ∧ y p = 1 ∧ y q = 1 then z else 0) +
          (if x p = 1 ∧ x q = 1 ∧ y p = 0 ∧ y q = 0 then (starRingEnd ℂ) z else 0) +
          (if x p = 1 ∧ x q = 1 ∧ y p = 1 ∧ y q = 1 then ((Complex.normSq z : ℝ) : ℂ) else 0)
        else 0
      let H (y x : Fin n → Fin 2) : ℂ :=
        -(∑ p : Fin n, ∑ q : Fin n,
          if p < q ∧ G.Adj p q then
            localEntry p q ((s : ℂ) * Complex.exp ((θ p q : ℂ) * Complex.I)) y x
          else 0)
      let isEigenvector (energy : ℝ) (v : (Fin n → Fin 2) → ℂ) : Prop :=
        ∀ y : Fin n → Fin 2, (∑ x : (Fin n → Fin 2), H y x * v x) = (energy : ℂ) * v y
      let vacuum (x : Fin n → Fin 2) : ℂ := if x = (fun _ => 0) then 1 else 0
      let generatingPolynomial (v : (Fin n → Fin 2) → ℂ) (w : Fin n → ℂ) : ℂ :=
        ∑ x : (Fin n → Fin 2),
          v x * (Finset.univ.filter (fun k : Fin n => x k = 1)).prod (fun k => w k)
      ∃ energy : ℝ, ∃ v : (Fin n → Fin 2) → ℂ,
        v ≠ 0 ∧ isEigenvector energy v ∧
        (∀ otherEnergy : ℝ, ∀ u : (Fin n → Fin 2) → ℂ,
          u ≠ 0 → isEigenvector otherEnergy u → energy ≤ otherEnergy) ∧
        (∀ u : (Fin n → Fin 2) → ℂ, isEigenvector energy u →
          (∑ x : (Fin n → Fin 2), (starRingEnd ℂ) (u x) * (vacuum x - v x)) = 0) ∧
        (∃ r : ℝ, 1 < r ∧ ∀ w : Fin n → ℂ,
          (∀ k : Fin n, ‖w k‖ < r) → generatingPolynomial v w ≠ 0)
