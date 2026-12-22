import EulerTwoSiteGate

open scoped BigOperators

namespace LeeYang6920

private theorem evaluateBits_relabel {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (c : (κ → Fin 2) → ℂ) (z : ι → ℂ) :
    evaluateBits (fun bits => c (bits ∘ e.symm)) z = evaluateBits c (z ∘ e.symm) := by
  unfold evaluateBits
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl (Fin 2))) _ _ fun bits => ?_
  congr 1
  unfold bitMonomial
  refine Fintype.prod_equiv e _ _ fun i => ?_
  simp [Equiv.arrowCongr_apply]

private theorem bitStable_kernel_iff {n : ℕ} (A : Matrix (Occupation n) (Occupation n) ℂ) :
    bitStable (fun _ => 1) (kernelCoefficients A) ↔
      ∀ w z : Fin n → ℂ, (∀ i, ‖w i‖ < 1) → (∀ i, ‖z i‖ < 1) →
        kernelPolynomial A w z ≠ 0 := by
  constructor
  · intro h w z hw hz
    exact h (Sum.elim w z) (fun i => by
      cases i with
      | inl j => exact hw j
      | inr j => exact hz j)
  · intro h v hv
    have he : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by
      funext i
      cases i <;> rfl
    rw [← he]
    exact h _ _ (fun i => hv (.inl i)) (fun i => hv (.inr i))

private def diagonalBits {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℂ)
    (bits : ι ⊕ ι → Fin 2) : ℂ :=
  if (bits ∘ Sum.inl) = (bits ∘ Sum.inr) then ∏ i, if bits (.inl i) = 1 then c i else 1 else 0

private theorem evaluateBits_diagonalBits {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c w z : ι → ℂ) :
    evaluateBits (diagonalBits c) (Sum.elim w z) = ∏ i, (1 + c i * w i * z i) := by
  have hsplit : evaluateBits (diagonalBits c) (Sum.elim w z) =
      ∑ row : ι → Fin 2, ∑ col : ι → Fin 2,
        (if row = col then ∏ i, if row i = 1 then c i else 1 else 0) *
          bitMonomial row w * bitMonomial col z := by
    unfold evaluateBits
    rw [← Fintype.sum_prod_type (fun p : (ι → Fin 2) × (ι → Fin 2) =>
      (if p.1 = p.2 then ∏ i, if p.1 i = 1 then c i else 1 else 0) *
        bitMonomial p.1 w * bitMonomial p.2 z)]
    refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ι ι (Fin 2)) _ _ fun b => ?_
    simp only [diagonalBits, bitMonomial, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
    exact (mul_assoc _ _ _).symm
  rw [hsplit]
  calc
    _ = ∑ row : ι → Fin 2, (∏ i, if row i = 1 then c i else 1) *
          bitMonomial row w * bitMonomial row z := by
      refine Finset.sum_congr rfl fun row _ => ?_
      rw [Finset.sum_eq_single row]
      · simp
      · intro col _ hne
        simp [Ne.symm hne]
      · simp
    _ = ∑ row : ι → Fin 2, ∏ i, if row i = 1 then c i * w i * z i else 1 := by
      refine Finset.sum_congr rfl fun row _ => ?_
      simp only [bitMonomial]
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : row i = 1 <;> simp [hi]
    _ = _ := by
      rw [← Fintype.prod_sum (fun i (b : Fin 2) => if b = 1 then c i * w i * z i else 1)]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [Fin.sum_univ_two]

private theorem diagonalFactor_ne_zero {c w z : ℂ}
    (hc : ‖c‖ ≤ 1) (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) : 1 + c * w * z ≠ 0 := by
  have hcw : ‖c‖ * ‖w‖ ≤ ‖w‖ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (norm_nonneg w)
  have hnorm : ‖c * w * z‖ < 1 := by
    rw [Complex.norm_mul, Complex.norm_mul]
    calc
      _ ≤ ‖w‖ * ‖z‖ := mul_le_mul_of_nonneg_right hcw (norm_nonneg z)
      _ ≤ ‖w‖ * 1 := mul_le_mul_of_nonneg_left hz.le (norm_nonneg w)
      _ < 1 := by simpa only [mul_one] using hw
  intro hzero
  have he : c * w * z = -(1 : ℂ) := eq_neg_of_add_eq_zero_right hzero
  rw [he, norm_neg, norm_one] at hnorm
  exact (lt_irrefl (1 : ℝ)) hnorm

abbrev EdgeSpectator {n : ℕ} (p q : Fin n) := {i : Fin n // i ≠ p ∧ i ≠ q}

/-- The active matrix uses the ordered legs p, q. The spectator condition is the frozen one. -/
def edgeWithSpectators {n : ℕ} (p q : Fin n) (A : Matrix (Occupation 2) (Occupation 2) ℂ) :
    Matrix (Occupation n) (Occupation n) ℂ :=
  Matrix.of fun row col =>
    if ∀ i : Fin n, i ≠ p → i ≠ q → row i = col i then
      A ![row p, row q] ![col p, col q]
    else 0

private def edgeSites {n : ℕ} {p q : Fin n} (hpq : p ≠ q) :
    Fin 2 ⊕ EdgeSpectator p q ≃ Fin n where
  toFun := Sum.elim ![p, q] Subtype.val
  invFun i :=
    if hip : i = p then .inl 0
    else if hiq : i = q then .inl 1
    else .inr ⟨i, hip, hiq⟩
  left_inv := by
    rintro (b | ⟨i, hip, hiq⟩)
    · fin_cases b
      · change (if h : p = p then Sum.inl 0 else _) = Sum.inl 0
        simp
      · change (if h : q = p then Sum.inl 0 else if hq : q = q then Sum.inl 1 else _) = Sum.inl 1
        simp [Ne.symm hpq]
    · simp [hip, hiq]
  right_inv := by
    intro i
    by_cases hip : i = p
    · simp [hip]
    · by_cases hiq : i = q
      · subst i
        simp [Ne.symm hpq]
      · simp [hip, hiq]

private def edgeKernelLegs {n : ℕ} {p q : Fin n} (hpq : p ≠ q) :
    (Fin 2 ⊕ Fin 2) ⊕ (EdgeSpectator p q ⊕ EdgeSpectator p q) ≃ Fin n ⊕ Fin n :=
  (Equiv.sumSumSumComm (Fin 2) (Fin 2) (EdgeSpectator p q) (EdgeSpectator p q)).trans
    (Equiv.sumCongr (edgeSites hpq) (edgeSites hpq))

theorem kernelPolynomial_edgeWithSpectators {n : ℕ} {p q : Fin n} (hpq : p ≠ q)
    (A : Matrix (Occupation 2) (Occupation 2) ℂ) (w z : Fin n → ℂ) :
    kernelPolynomial (edgeWithSpectators p q A) w z =
      kernelPolynomial A ![w p, w q] ![z p, z q] *
        ∏ i : EdgeSpectator p q, (1 + w i.val * z i.val) := by
  let e := edgeKernelLegs hpq
  have hcoeff : (fun bits => kernelCoefficients (edgeWithSpectators p q A) (bits ∘ e.symm)) =
      tensorBits (kernelCoefficients A) (diagonalBits (fun _ : EdgeSpectator p q => 1)) := by
    funext bits
    let full := bits ∘ e.symm
    have hwp : e (.inl (.inl 0)) = .inl p := rfl
    have hwq : e (.inl (.inl 1)) = .inl q := rfl
    have hzp : e (.inl (.inr 0)) = .inr p := rfl
    have hzq : e (.inl (.inr 1)) = .inr q := rfl
    have hrow : ![full (.inl p), full (.inl q)] = fun b => bits (.inl (.inl b)) := by
      funext b
      fin_cases b
      · change bits (e.symm (.inl p)) = bits (.inl (.inl 0))
        rw [← hwp, e.symm_apply_apply]
      · change bits (e.symm (.inl q)) = bits (.inl (.inl 1))
        rw [← hwq, e.symm_apply_apply]
    have hcol : ![full (.inr p), full (.inr q)] = fun b => bits (.inl (.inr b)) := by
      funext b
      fin_cases b
      · change bits (e.symm (.inr p)) = bits (.inl (.inr 0))
        rw [← hzp, e.symm_apply_apply]
      · change bits (e.symm (.inr q)) = bits (.inl (.inr 1))
        rw [← hzq, e.symm_apply_apply]
    have hspecRow (i : EdgeSpectator p q) : full (.inl i.val) = bits (.inr (.inl i)) :=
      congrArg bits (e.symm_apply_apply (.inr (.inl i)))
    have hspecCol (i : EdgeSpectator p q) : full (.inr i.val) = bits (.inr (.inr i)) :=
      congrArg bits (e.symm_apply_apply (.inr (.inr i)))
    have hspectator :
        (∀ i : Fin n, i ≠ p → i ≠ q → full (.inl i) = full (.inr i)) ↔
          (fun i : EdgeSpectator p q => bits (.inr (.inl i))) =
            (fun i : EdgeSpectator p q => bits (.inr (.inr i))) := by
      constructor
      · intro h
        funext i
        exact (hspecRow i).symm.trans ((h i.val i.property.1 i.property.2).trans (hspecCol i))
      · intro h i hip hiq
        let j : EdgeSpectator p q := ⟨i, hip, hiq⟩
        exact (hspecRow j).trans ((congrFun h j).trans (hspecCol j).symm)
    change
      (if ∀ i : Fin n, i ≠ p → i ≠ q → full (.inl i) = full (.inr i) then
        A ![full (.inl p), full (.inl q)] ![full (.inr p), full (.inr q)] else 0) =
      A (fun b => bits (.inl (.inl b))) (fun b => bits (.inl (.inr b))) *
        (if (fun i : EdgeSpectator p q => bits (.inr (.inl i))) =
            (fun i : EdgeSpectator p q => bits (.inr (.inr i))) then
          ∏ i : EdgeSpectator p q, if bits (.inr (.inl i)) = 1 then (1 : ℂ) else 1
        else 0)
    rw [hrow, hcol]
    by_cases heq : (fun i : EdgeSpectator p q => bits (.inr (.inl i))) =
        (fun i : EdgeSpectator p q => bits (.inr (.inr i)))
    · simp only [ite_eq_left (hspectator.mpr heq), ite_eq_left heq, ite_self,
        Finset.prod_const_one, mul_one]
    · have hnone := fun ha => heq (hspectator.mp ha)
      simp only [ite_eq_right hnone, ite_eq_right heq, mul_zero]
  have hvars : Sum.elim w z ∘ e =
      Sum.elim (Sum.elim ![w p, w q] ![z p, z q])
        (Sum.elim (fun i : EdgeSpectator p q => w i.val)
          (fun i : EdgeSpectator p q => z i.val)) := by
    funext i
    rcases i with ((b | b) | (j | j))
    · fin_cases b <;> rfl
    · fin_cases b <;> rfl
    · rfl
    · rfl
  have heval := evaluateBits_relabel e (kernelCoefficients (edgeWithSpectators p q A))
    (Sum.elim w z ∘ e)
  have heback : (Sum.elim w z ∘ e) ∘ e.symm = Sum.elim w z := by
    funext i
    change Sum.elim w z (e (e.symm i)) = Sum.elim w z i
    rw [e.apply_symm_apply]
  rw [heback, hcoeff, hvars, evaluateBits_tensorBits] at heval
  change evaluateBits (kernelCoefficients (edgeWithSpectators p q A)) (Sum.elim w z) = _
  rw [← heval]
  change kernelPolynomial A ![w p, w q] ![z p, z q] *
    evaluateBits (diagonalBits (fun _ : EdgeSpectator p q => 1))
      (Sum.elim (fun i : EdgeSpectator p q => w i.val) (fun i : EdgeSpectator p q => z i.val)) = _
  simp only [evaluateBits_diagonalBits, one_mul]

theorem bitStable_edgeWithSpectators {n : ℕ} {p q : Fin n} (hpq : p ≠ q)
    (A : Matrix (Occupation 2) (Occupation 2) ℂ)
    (hA : bitStable (fun _ => 1) (kernelCoefficients A)) :
    bitStable (fun _ => 1) (kernelCoefficients (edgeWithSpectators p q A)) := by
  apply (bitStable_kernel_iff _).mpr
  intro w z hw hz
  rw [kernelPolynomial_edgeWithSpectators hpq]
  apply mul_ne_zero
  · apply (bitStable_kernel_iff A).mp hA
    · exact Fin.forall_fin_two.mpr ⟨hw p, hw q⟩
    · exact Fin.forall_fin_two.mpr ⟨hz p, hz q⟩
  · refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    simpa only [one_mul] using (diagonalFactor_ne_zero
      (c := 1) (by rw [norm_one]) (hw i.val) (hz i.val))

theorem bitStable_phaseEulerEdge {n : ℕ} {p q : Fin n} (hpq : p ≠ q)
    {t s θ : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (hs₁ : s < 1)
    (hstep : t * ((1 + s ^ 2) / 4) ≤ 1) :
    bitStable (fun _ => 1)
      (kernelCoefficients (edgeWithSpectators p q (phaseEulerTwoSite t s θ))) :=
  bitStable_edgeWithSpectators hpq _ (bitStable_phaseEulerTwoSite ht hs hs₁ hstep)

/-- Each occupied site contributes its diagonal weight. -/
def diagonalBitMatrix {n : ℕ} (c : Fin n → ℂ) : Matrix (Occupation n) (Occupation n) ℂ :=
  Matrix.of fun row col =>
    if row = col then ∏ i, if row i = 1 then c i else 1 else 0

theorem kernelPolynomial_diagonalBitMatrix {n : ℕ} (c w z : Fin n → ℂ) :
    kernelPolynomial (diagonalBitMatrix c) w z = ∏ i, (1 + c i * w i * z i) :=
  evaluateBits_diagonalBits c w z

theorem bitStable_diagonalBitMatrix {n : ℕ} (c : Fin n → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) :
    bitStable (fun _ => 1) (kernelCoefficients (diagonalBitMatrix c)) := by
  apply (bitStable_kernel_iff _).mpr
  intro w z hw hz
  rw [kernelPolynomial_diagonalBitMatrix]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => diagonalFactor_ne_zero (hc i) (hw i) (hz i)

noncomputable def oneSiteDamping {n : ℕ} (p : Fin n) (t : ℝ) (rate : ℂ) :
    Matrix (Occupation n) (Occupation n) ℂ :=
  diagonalBitMatrix fun i => if i = p then Complex.exp (-((t : ℂ) * rate)) else 1

theorem oneSiteDamping_apply {n : ℕ} (p : Fin n) (t : ℝ) (rate : ℂ)
    (row col : Occupation n) :
    oneSiteDamping p t rate row col =
      if row = col then if row p = 1 then Complex.exp (-((t : ℂ) * rate)) else 1 else 0 := by
  unfold oneSiteDamping diagonalBitMatrix
  by_cases he : row = col
  · simp only [Matrix.of_apply, ite_eq_left he]
    calc
      _ = ∏ i : Fin n, if i = p then
          (if row i = 1 then Complex.exp (-((t : ℂ) * rate)) else 1) else 1 := by
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hi : i = p <;> simp [hi]
      _ = _ := Fintype.prod_ite_eq' p _
  · simp [he]

theorem kernelPolynomial_oneSiteDamping {n : ℕ} (p : Fin n) (t : ℝ) (rate : ℂ)
    (w z : Fin n → ℂ) :
    kernelPolynomial (oneSiteDamping p t rate) w z =
      (1 + Complex.exp (-((t : ℂ) * rate)) * w p * z p) *
        ∏ i ∈ Finset.univ.erase p, (1 + w i * z i) := by
  unfold oneSiteDamping
  rw [kernelPolynomial_diagonalBitMatrix]
  let f : Fin n → ℂ := fun i =>
    1 + (if i = p then Complex.exp (-((t : ℂ) * rate)) else 1) * w i * z i
  change (∏ i, f i) = _
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ p)]
  have hp : f p = 1 + Complex.exp (-((t : ℂ) * rate)) * w p * z p := by simp [f]
  rw [hp]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hip : i ≠ p := (Finset.mem_erase.mp hi).1
  simp [f, hip]

theorem bitStable_oneSiteDamping {n : ℕ} (p : Fin n) {t : ℝ} {rate : ℂ}
    (ht : 0 ≤ t) (hrate : 0 ≤ rate.re) :
    bitStable (fun _ => 1) (kernelCoefficients (oneSiteDamping p t rate)) := by
  unfold oneSiteDamping
  apply bitStable_diagonalBitMatrix
  intro i
  by_cases hi : i = p
  · rw [ite_eq_left hi, Complex.norm_exp, Real.exp_le_one_iff]
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact neg_nonpos.mpr (mul_nonneg ht hrate)
  · rw [ite_eq_right hi, norm_one]

end LeeYang6920
