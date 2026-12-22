import FrozenGroundComposition

open Filter
open scoped BigOperators ComplexConjugate Matrix Matrix.Norms.Operator Topology

namespace LeeYang6920

private abbrev GroundMatrix (n : ℕ) := Matrix (Occupation n) (Occupation n) ℂ

private theorem star_physicalEdgeEntry {n : ℕ} (p q : Fin n) (z : ℂ)
    (y x : Occupation n) :
    star (physicalEdgeEntry p q z x y) = physicalEdgeEntry p q z y x := by
  classical
  have hswap :
      (∀ k : Fin n, k ≠ p → k ≠ q → x k = y k) ↔
      (∀ k : Fin n, k ≠ p → k ≠ q → y k = x k) := by
    constructor <;> intro h k hp hq <;> exact (h k hp hq).symm
  change (starRingEnd ℂ) (physicalEdgeEntry p q z x y) = physicalEdgeEntry p q z y x
  unfold physicalEdgeEntry
  by_cases h : ∀ k : Fin n, k ≠ p → k ≠ q → y k = x k
  · have hx := hswap.mpr h
    simp only [ite_eq_left hx, ite_eq_left h, map_add, apply_ite (starRingEnd ℂ),
      map_one, map_zero, starRingEnd_self_apply, Complex.conj_ofReal,
      and_assoc, and_left_comm, and_comm]
    ac_rfl
  · have hx : ¬ ∀ k : Fin n, k ≠ p → k ≠ q → x k = y k :=
      fun hxy => h (hswap.mp hxy)
    simp only [ite_eq_right hx, ite_eq_right h, map_zero]

/-- The literal frozen Hamiltonian is Hermitian for arbitrary real edge angles. -/
theorem physicalHamiltonian_isHermitian {n : ℕ} (G : SimpleGraph (Fin n))
    (s : ℝ) (θ : Fin n → Fin n → ℝ) :
    (physicalHamiltonian G s θ).IsHermitian := by
  classical
  apply Matrix.IsHermitian.ext
  intro y x
  simp only [physicalHamiltonian_apply, star_neg, star_sum]
  apply congrArg Neg.neg
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  by_cases hpq : p < q ∧ G.Adj p q
  · simp only [ite_eq_left hpq, star_physicalEdgeEntry]
  · simp only [ite_eq_right hpq, star_zero]

private theorem normalizedGibbsPower_diagonal {n : ℕ} (e : Occupation n → ℝ)
    (E T : ℝ) (m : ℕ) :
    normalizedGibbsPower (Matrix.diagonal (fun i => (e i : ℂ))) E T m =
      Matrix.diagonal (fun i => ((Real.exp (T * (E - e i)) ^ (m + 1) : ℝ) : ℂ)) := by
  change (↑(Real.exp (((m + 1 : ℕ) : ℝ) * T * E)) : ℂ) •
    NormedSpace.exp ((-T) • Matrix.diagonal (fun i => (e i : ℂ))) ^ (m + 1) = _
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal, Pi.exp_def, Matrix.diagonal_pow,
    ← Matrix.diagonal_smul]
  apply congrArg (Matrix.diagonal : (Occupation n → ℂ) → GroundMatrix n)
  funext i
  change (↑(Real.exp (((m + 1 : ℕ) : ℝ) * T * E)) : ℂ) *
    (NormedSpace.exp ((-T) • (e i : ℂ))) ^ (m + 1) =
      ((Real.exp (T * (E - e i)) ^ (m + 1) : ℝ) : ℂ)
  have hs : (-T) • (e i : ℂ) = ((-T * e i : ℝ) : ℂ) :=
    (RCLike.real_smul_eq_coe_mul (-T) (e i : ℂ)).trans (Complex.ofReal_mul _ _).symm
  rw [hs, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul]
  apply congrArg (fun x : ℝ => (x : ℂ))
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul]
  congr 1
  ring

/-- A finite Hermitian occupation matrix has a least-energy projector, including
the case of a degenerate ground eigenspace. Its normalized positive Gibbs powers
converge to this projector for every positive time. -/
theorem exists_ground_projector_tendsto_normalizedGibbsPower {n : ℕ}
    (H : GroundMatrix n) (hH : H.IsHermitian) :
    ∃ (E : ℝ) (P : GroundMatrix n),
      P ≠ 0 ∧ P.IsHermitian ∧ H * P = (E : ℂ) • P ∧
      (∀ u : Occupation n → ℂ, H *ᵥ u = (E : ℂ) • u → P *ᵥ u = u) ∧
      (∀ (E' : ℝ) (u : Occupation n → ℂ), u ≠ 0 →
        H *ᵥ u = (E' : ℂ) • u → E ≤ E') ∧
      (∀ T : ℝ, 0 < T → Tendsto (normalizedGibbsPower H E T) atTop (𝓝 P)) := by
  classical
  let e := hH.eigenvalues
  obtain ⟨i₀, _, hmin⟩ :=
    Finset.univ.exists_min_image e ⟨(0 : Occupation n), Finset.mem_univ _⟩
  let E := e i₀
  have hE (i : Occupation n) : E ≤ e i := hmin i (Finset.mem_univ i)
  let D : GroundMatrix n := Matrix.diagonal (fun i => (e i : ℂ))
  let mask : Occupation n → ℂ := fun i => if e i = E then 1 else 0
  let Q : GroundMatrix n := Matrix.diagonal mask
  let U := hH.eigenvectorUnitary
  let W : GroundMatrix n := U
  let V : GroundMatrix n := star W
  let C := Unitary.conjStarAlgAut ℂ (GroundMatrix n) U
  have hC (X : GroundMatrix n) : C X = W * X * V := rfl
  have hCD : H = C D := hH.spectral_theorem
  let P := C Q
  have hVW : V * W = 1 := Unitary.coe_star_mul_self U
  have hWV : W * V = 1 := Unitary.coe_mul_star_self U
  have hQne : Q ≠ 0 := by
    intro hz
    have hi := congrArg (fun A : GroundMatrix n => A i₀ i₀) hz
    simp [Q, mask, E] at hi
  have hPne : P ≠ 0 := by
    intro hz
    apply hQne
    apply C.injective
    exact hz.trans (map_zero C).symm
  have hQherm : Q.IsHermitian := by
    apply Matrix.isHermitian_diagonal_iff.mpr
    intro i
    by_cases hi : e i = E
    · simp [mask, hi]
    · simp [mask, hi]
  have hPherm : P.IsHermitian := by
    change (C Q).IsHermitian
    rw [hC]
    exact Matrix.isHermitian_mul_mul_conjTranspose W hQherm
  have hDQ : D * Q = (E : ℂ) • Q := by
    change Matrix.diagonal (fun i => (e i : ℂ)) * Matrix.diagonal mask =
      (E : ℂ) • Matrix.diagonal mask
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
    apply congrArg (Matrix.diagonal : (Occupation n → ℂ) → GroundMatrix n)
    funext i
    change (e i : ℂ) * mask i = (E : ℂ) * mask i
    by_cases hi : e i = E <;> simp [mask, hi]
  have hHP : H * P = (E : ℂ) • P := by
    change H * C Q = (E : ℂ) • C Q
    rw [hCD, ← map_mul, hDQ, map_smul]
  have hcoord (E' : ℝ) (u : Occupation n → ℂ) (hu : H *ᵥ u = (E' : ℂ) • u) :
      D *ᵥ (V *ᵥ u) = (E' : ℂ) • (V *ᵥ u) := by
    have hVD : V * H = D * V := by
      rw [hCD, hC]
      calc
        V * (W * D * V) = (V * W) * D * V := by simp only [mul_assoc]
        _ = _ := by rw [hVW, one_mul]
    calc
      D *ᵥ (V *ᵥ u) = (V * H) *ᵥ u := by rw [Matrix.mulVec_mulVec, ← hVD]
      _ = V *ᵥ ((E' : ℂ) • u) := by rw [← Matrix.mulVec_mulVec, hu]
      _ = _ := Matrix.mulVec_smul _ _ _
  have hcoordValue (E' : ℝ) (u : Occupation n → ℂ)
      (hu : H *ᵥ u = (E' : ℂ) • u) (i : Occupation n) :
      (e i : ℂ) * (V *ᵥ u) i = (E' : ℂ) * (V *ᵥ u) i := by
    have hi := congrFun (hcoord E' u hu) i
    change (Matrix.diagonal (fun j => (e j : ℂ)) *ᵥ (V *ᵥ u)) i =
      (E' : ℂ) * (V *ᵥ u) i at hi
    exact (Matrix.mulVec_diagonal _ _ _).symm.trans hi
  have hrecover (u : Occupation n → ℂ) : W *ᵥ (V *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, hWV, Matrix.one_mulVec]
  have hfix (u : Occupation n → ℂ) (hu : H *ᵥ u = (E : ℂ) • u) : P *ᵥ u = u := by
    have hQu : Q *ᵥ (V *ᵥ u) = V *ᵥ u := by
      funext i
      change (Matrix.diagonal mask *ᵥ (V *ᵥ u)) i = _
      rw [Matrix.mulVec_diagonal]
      by_cases hi : e i = E
      · simp [mask, hi]
      · have hv : (V *ᵥ u) i = 0 := by
          by_contra hne
          exact hi (Complex.ofReal_injective (mul_right_cancel₀ hne (hcoordValue E u hu i)))
        rw [hv, mul_zero]
    change C Q *ᵥ u = u
    rw [hC, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQu, hrecover]
  have hleast (E' : ℝ) (u : Occupation n → ℂ) (hu : u ≠ 0)
      (he : H *ᵥ u = (E' : ℂ) • u) : E ≤ E' := by
    have hv : V *ᵥ u ≠ 0 := by
      intro hz
      apply hu
      rw [← hrecover u, hz, Matrix.mulVec_zero]
    have hi : ∃ i : Occupation n, (V *ᵥ u) i ≠ 0 := by
      by_contra! hzero
      exact hv (funext hzero)
    obtain ⟨i, hi⟩ := hi
    have hEi : e i = E' :=
      Complex.ofReal_injective (mul_right_cancel₀ hi (hcoordValue E' u he i))
    exact hEi ▸ hE i
  refine ⟨E, P, hPne, hPherm, hHP, hfix, hleast, ?_⟩
  intro T hT
  let q : Occupation n → ℝ := fun i => Real.exp (T * (E - e i))
  let f : ℕ → Occupation n → ℂ := fun m i => ((q i ^ (m + 1) : ℝ) : ℂ)
  have hTendsto : Tendsto f atTop (𝓝 mask) := by
    apply tendsto_pi_nhds.mpr
    intro i
    by_cases hi : e i = E
    · simp [f, q, mask, hi]
    · have hlt : q i < 1 := Real.exp_lt_one_iff.mpr
        (mul_neg_of_pos_of_neg hT (sub_neg.mpr (lt_of_le_of_ne (hE i) (Ne.symm hi))))
      have hpow : Tendsto (fun m : ℕ => q i ^ (m + 1)) atTop (𝓝 (0 : ℝ)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hlt).comp
          (tendsto_add_atTop_nat 1)
      have hcast : Tendsto (fun m : ℕ => ((q i ^ (m + 1) : ℝ) : ℂ)) atTop
          (𝓝 ((0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hpow
      have hm : mask i = 0 := ite_eq_right hi
      rw [Complex.ofReal_zero] at hcast
      rw [hm]
      exact hcast
  have hCcont : Continuous (C : GroundMatrix n → GroundMatrix n) := by
    change Continuous (fun X : GroundMatrix n => W * X * V)
    exact (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hDiag : Continuous (Matrix.diagonal : (Occupation n → ℂ) → GroundMatrix n) :=
    continuous_id.matrix_diagonal
  have hlim := ((hCcont.comp hDiag).tendsto mask).comp hTendsto
  change Tendsto (fun m => C (Matrix.diagonal (f m))) atTop (𝓝 P) at hlim
  apply hlim.congr
  intro m
  rw [← normalizedGibbsPower_diagonal e E T m]
  unfold normalizedGibbsPower
  rw [map_smul, map_pow]
  have hscaled : C ((-T) • D) = (-T) • H := by
    calc
      C ((-T) • D) = C (((-T : ℝ) : ℂ) • D) :=
        congrArg (fun X : GroundMatrix n => C X)
          (RCLike.real_smul_eq_coe_smul (K := ℂ) (-T) D)
      _ = ((-T : ℝ) : ℂ) • C D := map_smul C _ _
      _ = (-T) • H := by
        rw [← hCD]
        exact (RCLike.real_smul_eq_coe_smul (K := ℂ) (-T) H).symm
  have hexp : C (NormedSpace.exp ((-T) • D)) = NormedSpace.exp ((-T) • H) := by
    calc
      C (NormedSpace.exp ((-T) • D)) = NormedSpace.exp (C ((-T) • D)) := by
        rw [hC, hC]
        exact (Matrix.exp_units_conj (Unitary.toUnits U) ((-T) • D)).symm
      _ = _ := congrArg (fun X : GroundMatrix n => NormedSpace.exp X) hscaled
  change (Real.exp (((m + 1 : ℕ) : ℝ) * T * E) : ℂ) •
      C (NormedSpace.exp ((-T) • D)) ^ (m + 1) = _
  rw [hexp]

end LeeYang6920
