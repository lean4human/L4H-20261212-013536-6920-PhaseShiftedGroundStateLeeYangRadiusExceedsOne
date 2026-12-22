import BoundaryContraction
import Mathlib.Data.Matrix.Mul

open scoped BigOperators

namespace LeeYang6920

abbrev Occupation (n : ℕ) := Fin n → Fin 2

/-- Row and column variables carry independent binary occupations. -/
def kernelCoefficients {n l : ℕ} (A : Matrix (Occupation n) (Occupation l) ℂ)
    (bits : Fin n ⊕ Fin l → Fin 2) : ℂ :=
  A (bits ∘ Sum.inl) (bits ∘ Sum.inr)

def kernelPolynomial {n l : ℕ} (A : Matrix (Occupation n) (Occupation l) ℂ)
    (w : Fin n → ℂ) (z : Fin l → ℂ) : ℂ :=
  evaluateBits (kernelCoefficients A) (Sum.elim w z)

private theorem evaluateBits_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (c : (κ → Fin 2) → ℂ) (z : ι → ℂ) :
    evaluateBits (fun bits => c (bits ∘ e.symm)) z = evaluateBits c (z ∘ e.symm) := by
  unfold evaluateBits
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl (Fin 2))) _ _ fun bits => ?_
  congr 1
  unfold bitMonomial
  refine Fintype.prod_equiv e _ _ fun i => ?_
  simp [Equiv.arrowCongr_apply]

/-- Tensor product with the variables of the two factors kept disjoint. -/
def tensorBits {ι κ : Type*} (a : (ι → Fin 2) → ℂ) (b : (κ → Fin 2) → ℂ)
    (bits : ι ⊕ κ → Fin 2) : ℂ :=
  a (bits ∘ Sum.inl) * b (bits ∘ Sum.inr)

theorem evaluateBits_tensorBits {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (a : (ι → Fin 2) → ℂ) (b : (κ → Fin 2) → ℂ)
    (z : ι ⊕ κ → ℂ) :
    evaluateBits (tensorBits a b) z =
      evaluateBits a (z ∘ Sum.inl) * evaluateBits b (z ∘ Sum.inr) := by
  unfold evaluateBits
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type (fun p : (ι → Fin 2) × (κ → Fin 2) =>
    (a p.1 * bitMonomial p.1 (z ∘ Sum.inl)) * (b p.2 * bitMonomial p.2 (z ∘ Sum.inr)))]
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ι κ (Fin 2)) _ _ fun bits => ?_
  simp only [tensorBits, bitMonomial, Fintype.prod_sum_type]
  change (a (bits ∘ Sum.inl) * b (bits ∘ Sum.inr)) *
    ((∏ i : ι, if bits (.inl i) = 1 then z (.inl i) else 1) *
     (∏ i : κ, if bits (.inr i) = 1 then z (.inr i) else 1)) =
    (a (bits ∘ Sum.inl) * (∏ i : ι, if bits (.inl i) = 1 then z (.inl i) else 1)) *
      (b (bits ∘ Sum.inr) * (∏ i : κ, if bits (.inr i) = 1 then z (.inr i) else 1))
  ring

theorem kernelPolynomial_expansion {n l : ℕ} (A : Matrix (Occupation n) (Occupation l) ℂ)
    (w : Fin n → ℂ) (z : Fin l → ℂ) :
    kernelPolynomial A w z =
      ∑ y : Occupation n, ∑ x : Occupation l,
        A y x * ((Finset.univ.filter (fun i => y i = 1)).prod w) *
          ((Finset.univ.filter (fun i => x i = 1)).prod z) := by
  unfold kernelPolynomial evaluateBits
  rw [← Fintype.sum_prod_type (fun p : Occupation n × Occupation l =>
    A p.1 p.2 * ((Finset.univ.filter (fun i => p.1 i = 1)).prod w) *
      ((Finset.univ.filter (fun i => p.2 i = 1)).prod z))]
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (Fin n) (Fin l) (Fin 2))
    _ _ fun bits => ?_
  simp only [kernelCoefficients, bitMonomial, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.prod_filter]
  change A (bits ∘ Sum.inl) (bits ∘ Sum.inr) * (_ * _) =
    A (bits ∘ Sum.inl) (bits ∘ Sum.inr) * _ * _
  exact (mul_assoc _ _ _).symm

abbrev CompositionLegs (n m l : ℕ) := (Fin n ⊕ Fin m) ⊕ (Fin m ⊕ Fin l)

/-- Put the two copies of the first intermediary variable before all the spectators. -/
private def exposeIntermediary (n m l : ℕ) :
    Fin 2 ⊕ CompositionLegs n m l ≃ CompositionLegs n (m + 1) l where
  toFun
    | .inl i => if i = 0 then .inl (.inr 0) else .inr (.inl 0)
    | .inr (.inl (.inl j)) => .inl (.inl j)
    | .inr (.inl (.inr j)) => .inl (.inr j.succ)
    | .inr (.inr (.inl j)) => .inr (.inl j.succ)
    | .inr (.inr (.inr j)) => .inr (.inr j)
  invFun
    | .inl (.inl j) => .inr (.inl (.inl j))
    | .inl (.inr j) => Fin.cases (.inl 0) (fun i => .inr (.inl (.inr i))) j
    | .inr (.inl j) => Fin.cases (.inl 1) (fun i => .inr (.inr (.inl i))) j
    | .inr (.inr j) => .inr (.inr (.inr j))
  left_inv := by
    rintro (i | ((j | j) | (j | j)))
    · fin_cases i <;> rfl
    · rfl
    · simp
    · simp
    · rfl
  right_inv := by
    rintro ((j | j) | (j | j))
    · rfl
    · refine Fin.cases ?_ (fun i => ?_) j
      · rfl
      · simp
    · refine Fin.cases ?_ (fun i => ?_) j
      · rfl
      · simp
    · rfl

def compositionWord {n m l : ℕ} {R : Type*}
    (y : Fin n → R) (j k : Fin m → R) (x : Fin l → R) : CompositionLegs n m l → R :=
  Sum.elim (Sum.elim y j) (Sum.elim k x)

def contractIntermediary {n m l : ℕ}
    (c : (CompositionLegs n (m + 1) l → Fin 2) → ℂ) :
    (CompositionLegs n m l → Fin 2) → ℂ :=
  contractPair (fun bits => c (bits ∘ (exposeIntermediary n m l).symm))

private theorem compositionWord_cons {n m l : ℕ} {R : Type*}
    (y : Fin n → R) (j k : Fin m → R) (x : Fin l → R) (a b : R) :
    Sum.elim ![a, b] (compositionWord y j k x) ∘ (exposeIntermediary n m l).symm =
      compositionWord y (Fin.cons a j) (Fin.cons b k) x := by
  funext i
  rcases i with ((i | i) | (i | i))
  · rfl
  · refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp [exposeIntermediary, compositionWord]
  · refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp [exposeIntermediary, compositionWord]
  · rfl

theorem contractIntermediary_apply {n m l : ℕ}
    (c : (CompositionLegs n (m + 1) l → Fin 2) → ℂ)
    (y : Occupation n) (j k : Occupation m) (x : Occupation l) :
    contractIntermediary c (compositionWord y j k x) =
      c (compositionWord y (Fin.cons 0 j) (Fin.cons 0 k) x) +
        c (compositionWord y (Fin.cons 1 j) (Fin.cons 1 k) x) := by
  simp only [contractIntermediary, contractPair, pairSlice, compositionWord_cons]

/-- The contribution of one common intermediary bit to the tensor of matrix kernels. -/
theorem contractIntermediary_tensor_apply {n m l : ℕ}
    (A : Matrix (Occupation n) (Occupation (m + 1)) ℂ)
    (B : Matrix (Occupation (m + 1)) (Occupation l) ℂ)
    (y : Occupation n) (j k : Occupation m) (x : Occupation l) :
    contractIntermediary (tensorBits (kernelCoefficients A) (kernelCoefficients B))
        (compositionWord y j k x) =
      ∑ b : Fin 2, A y (Fin.cons b j) * B (Fin.cons b k) x := by
  rw [contractIntermediary_apply, Fin.sum_univ_two]
  rfl

/-- Evaluate the coefficient obtained by contracting all intermediary occupations. -/
def contractIntermediaries {n m l : ℕ} (c : (CompositionLegs n m l → Fin 2) → ℂ)
    (bits : Fin n ⊕ Fin l → Fin 2) : ℂ :=
  ∑ j : Occupation m, c (compositionWord (bits ∘ Sum.inl) j j (bits ∘ Sum.inr))

theorem contractIntermediaries_step {n m l : ℕ}
    (c : (CompositionLegs n (m + 1) l → Fin 2) → ℂ) :
    contractIntermediaries (contractIntermediary c) = contractIntermediaries c := by
  funext bits
  unfold contractIntermediaries
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Fin 2)).sum_comp
    (fun j => c (compositionWord (bits ∘ Sum.inl) j j (bits ∘ Sum.inr))),
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_two]
  exact contractIntermediary_apply c _ j j _

theorem contractIntermediaries_tensor {n m l : ℕ}
    (A : Matrix (Occupation n) (Occupation m) ℂ)
    (B : Matrix (Occupation m) (Occupation l) ℂ) :
    contractIntermediaries (tensorBits (kernelCoefficients A) (kernelCoefficients B)) =
      kernelCoefficients (A * B) := by
  funext bits
  rw [kernelCoefficients, Matrix.mul_apply]
  rfl

theorem evaluateBits_contractIntermediaries_tensor {n m l : ℕ}
    (A : Matrix (Occupation n) (Occupation m) ℂ)
    (B : Matrix (Occupation m) (Occupation l) ℂ) (w : Fin n → ℂ) (z : Fin l → ℂ) :
    evaluateBits (contractIntermediaries (tensorBits (kernelCoefficients A) (kernelCoefficients B)))
        (Sum.elim w z) = kernelPolynomial (A * B) w z := by
  rw [contractIntermediaries_tensor, kernelPolynomial]


private theorem bitStable_contractIntermediary {n m l : ℕ}
    (c : (CompositionLegs n (m + 1) l → Fin 2) → ℂ)
    (h : bitStable (fun _ => 1) c) :
    bitStable (fun _ => 1) (contractIntermediary c) ∨
      ∀ z : CompositionLegs n m l → ℂ, (∀ i, ‖z i‖ < 1) →
        evaluateBits (contractIntermediary c) z = 0 := by
  let e := exposeIntermediary n m l
  have hperm : bitStable (Sum.elim ![(1 : ℝ), 1] (fun _ => 1)) (fun bits => c (bits ∘ e.symm)) := by
    intro z hz
    rw [evaluateBits_reindex]
    apply h
    intro i
    have heq : Sum.elim ![(1 : ℝ), 1] (fun _ : CompositionLegs n m l => 1) (e.symm i) = 1 := by
      rcases e.symm i with (j | j)
      · fin_cases j <;> rfl
      · rfl
    exact heq ▸ hz (e.symm i)
  exact bitStable_contractPair_boundary zero_lt_one zero_lt_one (one_mul 1) hperm

private def removeEmptyLegs (n l : ℕ) : CompositionLegs n 0 l ≃ Fin n ⊕ Fin l :=
  Equiv.sumCongr (Equiv.sumEmpty (Fin n) (Fin 0)) (Equiv.emptySum (Fin 0) (Fin l))

private theorem bitStable_contractIntermediaries_zero {n l : ℕ}
    (c : (CompositionLegs n 0 l → Fin 2) → ℂ) (h : bitStable (fun _ => 1) c) :
    bitStable (fun _ => 1) (contractIntermediaries c) := by
  intro z hz
  have hc : contractIntermediaries c = fun bits => c (bits ∘ removeEmptyLegs n l) := by
    funext bits
    unfold contractIntermediaries
    simp only [Fintype.sum_unique]
    congr 1
    funext i
    rcases i with ((i | i) | (i | i))
    · rfl
    · exact i.elim0
    · exact i.elim0
    · rfl
  have hreindex := evaluateBits_reindex (removeEmptyLegs n l).symm c z
  simp only [Equiv.symm_symm] at hreindex
  rw [hc, hreindex]
  exact h (z ∘ removeEmptyLegs n l) (fun i => hz _)

private theorem coefficients_eq_zero_of_unit_polydisk {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : (ι → Fin 2) → ℂ)
    (h : ∀ z : ι → ℂ, (∀ i, ‖z i‖ < 1) → evaluateBits c z = 0) : c = 0 := by
  classical
  let support (bits : ι → Fin 2) := Finset.univ.filter fun i => bits i = 1
  have hsupport (b d : ι → Fin 2) (heq : support b = support d) : b = d := by
    funext i
    have hi : b i = 1 ↔ d i = 1 := by
      simpa [support] using (Finset.ext_iff.mp heq i)
    have hcases : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
    rcases hcases (b i) with hb | hb <;> rcases hcases (d i) with hd | hd <;>
      simp_all
  have hc (t : Finset ι) : ∀ b, support b = t → c b = 0 := by
    refine Finset.strongInductionOn t ?_
    intro t ih b hb
    let z : ι → ℂ := fun i => if i ∈ t then (1 / 2 : ℂ) else 0
    have hz (i : ι) : ‖z i‖ < 1 := by
      by_cases hi : i ∈ t
      · simp [z, hi]
        norm_num
      · simp [z, hi]
    have he := h z hz
    rw [evaluateBits, Finset.sum_eq_single b] at he
    · have hmono : bitMonomial b z ≠ 0 := by
        unfold bitMonomial
        refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
        by_cases hi : b i = 1
        · have hit : i ∈ t := by simp [← hb, support, hi]
          simp [hi, z, hit]
        · simp [hi]
      exact (mul_eq_zero.mp he).resolve_right hmono
    · intro d _ hdb
      by_cases hd : support d ⊆ t
      · have hdt : support d ≠ t := fun heq => hdb (hsupport d b (heq.trans hb.symm))
        rw [ih _ (Finset.ssubset_iff_subset_ne.mpr ⟨hd, hdt⟩) d rfl, zero_mul]
      · obtain ⟨i, hi, hit⟩ := Finset.not_subset.mp hd
        have hdi : d i = 1 := by simpa [support] using hi
        have hmono : bitMonomial d z = 0 := by
          unfold bitMonomial
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hdi, z, hit])
        rw [hmono, mul_zero]
    · simp
  funext b
  exact hc (support b) b rfl

theorem bitStable_contractIntermediaries {n m l : ℕ}
    (c : (CompositionLegs n m l → Fin 2) → ℂ) (h : bitStable (fun _ => 1) c)
    (hn : contractIntermediaries c ≠ 0) :
    bitStable (fun _ => 1) (contractIntermediaries c) := by
  induction m with
  | zero => exact bitStable_contractIntermediaries_zero c h
  | succ m ih =>
      rw [← contractIntermediaries_step c]
      have hn' : contractIntermediaries (contractIntermediary c) ≠ 0 := by
        rwa [contractIntermediaries_step]
      rcases bitStable_contractIntermediary c h with hs | hz
      · exact ih (contractIntermediary c) hs hn'
      · have he := coefficients_eq_zero_of_unit_polydisk _ hz
        exfalso
        apply hn'
        rw [he]
        funext bits
        simp [contractIntermediaries]

/-- Unit-polydisk-stable matrix kernels compose whenever the product is nonzero. -/
theorem bitStable_kernelCoefficients_mul {n m l : ℕ}
    (A : Matrix (Occupation n) (Occupation m) ℂ)
    (B : Matrix (Occupation m) (Occupation l) ℂ)
    (ha : bitStable (fun _ => 1) (kernelCoefficients A))
    (hb : bitStable (fun _ => 1) (kernelCoefficients B)) (hn : A * B ≠ 0) :
    bitStable (fun _ => 1) (kernelCoefficients (A * B)) := by
  have ht : bitStable (fun _ => 1) (tensorBits (kernelCoefficients A) (kernelCoefficients B)) := by
    intro z hz
    rw [evaluateBits_tensorBits]
    exact mul_ne_zero (ha _ (fun i => hz (.inl i))) (hb _ (fun i => hz (.inr i)))
  rw [← contractIntermediaries_tensor]
  apply bitStable_contractIntermediaries _ ht
  rw [contractIntermediaries_tensor]
  intro h
  apply hn
  ext y x
  exact congrFun h (Sum.elim y x)

end LeeYang6920
