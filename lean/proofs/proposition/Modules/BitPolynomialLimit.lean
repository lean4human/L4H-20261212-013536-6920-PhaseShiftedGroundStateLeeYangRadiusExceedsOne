import HurwitzOneVariable
import KernelComposition
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Ring

open Set Filter
open scoped BigOperators Topology

namespace LeeYang6920

/-- Fixed occupation indices give a common finite set of monomials. Coefficientwise
convergence therefore gives uniform convergence on every compact set. -/
theorem tendstoLocallyUniformlyOn_evaluateBits {ι α : Type*} [Fintype ι] [DecidableEq ι]
    {p : Filter α} {C : α → (ι → Fin 2) → ℂ} {c : (ι → Fin 2) → ℂ}
    (hC : ∀ b, Tendsto (fun j => C j b) p (𝓝 (c b))) :
    TendstoLocallyUniformlyOn (fun j => evaluateBits (C j)) (evaluateBits c) p univ := by
  classical
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mpr
  intro K _ hK
  obtain ⟨B, hB⟩ := hK.bddAbove_image
    (f := fun z : ι → ℂ => ‖z‖) continuous_norm.continuousOn
  let M : ℝ := (max 1 B) ^ Fintype.card ι
  have hM : 0 < M := pow_pos (zero_lt_one.trans_le (le_max_left 1 B)) _
  let N : ℝ := Fintype.card (ι → Fin 2)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hmono (b : ι → Fin 2) (z : ι → ℂ) (hz : z ∈ K) : ‖bitMonomial b z‖ ≤ M := by
    unfold bitMonomial
    rw [norm_prod]
    calc
      _ ≤ ∏ _ : ι, max 1 B := by
        apply Finset.prod_le_prod₀
        · intro i _
          exact norm_nonneg _
        · intro i _
          by_cases hi : b i = 1
          · rw [ite_eq_left hi]
            exact (norm_le_pi_norm z i).trans
              ((hB (mem_image_of_mem _ hz)).trans (le_max_right 1 B))
          · rw [ite_eq_right hi, norm_one]
            exact le_max_left 1 B
      _ = M := by simp [M]
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let η : ℝ := (ε / 2) / (N * M)
  have hη : 0 < η := div_pos (half_pos hε) (mul_pos hN hM)
  have hcoeff : ∀ᶠ j in p, ∀ b, dist (C j b) (c b) < η :=
    Filter.eventually_all.mpr fun b => Metric.tendsto_nhds.mp (hC b) η hη
  filter_upwards [hcoeff] with j hj
  intro z hz
  rw [dist_eq_norm]
  calc
    ‖evaluateBits c z - evaluateBits (C j) z‖ =
        ‖∑ b, (c b - C j b) * bitMonomial b z‖ := by
      simp only [evaluateBits, sub_mul, Finset.sum_sub_distrib]
    _ ≤ ∑ b, ‖(c b - C j b) * bitMonomial b z‖ := norm_sum_le _ _
    _ ≤ ∑ _b : ι → Fin 2, η * M := by
      apply Finset.sum_le_sum
      intro b _
      have hb := hj b
      rw [dist_comm, dist_eq_norm] at hb
      rw [norm_mul]
      exact mul_le_mul hb.le (hmono b z hz) (norm_nonneg _) hη.le
    _ = N * (η * M) := by simp [N, nsmul_eq_mul]
    _ = ε / 2 := by
      calc
        N * (η * M) = η * (N * M) := by ring
        _ = ε / 2 := div_mul_cancel₀ _ (mul_ne_zero hN.ne' hM.ne')
    _ < ε := half_lt_self hε

private theorem differentiable_bitEvaluation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : (ι → Fin 2) → ℂ) : Differentiable ℂ (evaluateBits c : (ι → ℂ) → ℂ) := by
  unfold evaluateBits bitMonomial
  apply Differentiable.fun_sum
  intro b _
  apply Differentiable.const_mul
  have hfactor (i : ι) :
      Differentiable ℂ (fun z : ι → ℂ => if b i = 1 then z i else 1) := by
    by_cases hi : b i = 1
    · simpa only [ite_eq_left hi] using (differentiable_apply (𝕜 := ℂ) i :
        Differentiable ℂ (fun z : ι → ℂ => z i))
    · simp only [ite_eq_right hi]
      exact differentiable_const _
  have hprod (s : Finset ι) :
      Differentiable ℂ (fun z : ι → ℂ => ∏ i ∈ s, if b i = 1 then z i else 1) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using
        (differentiable_const (1 : ℂ) : Differentiable ℂ (fun _ : ι → ℂ => (1 : ℂ)))
    | insert i s hi ih =>
        simp only [Finset.prod_insert hi]
        exact Differentiable.mul (hfactor i) ih
  exact hprod Finset.univ

/-- The Hurwitz closure on a polydisk, reduced to the complex line through a proposed
zero and a point where the limit is nonzero. -/
theorem bitStable_of_tendsto_coefficients {ι α : Type*} [Fintype ι] [DecidableEq ι]
    {p : Filter α} [p.NeBot] {radii : ι → ℝ}
    {C : α → (ι → Fin 2) → ℂ} {c : (ι → Fin 2) → ℂ}
    (hC : ∀ b, Tendsto (fun j => C j b) p (𝓝 (c b)))
    (hS : ∀ᶠ j in p, bitStable radii (C j))
    (hw : ∃ w : ι → ℂ, (∀ i, ‖w i‖ < radii i) ∧ evaluateBits c w ≠ 0) :
    bitStable radii c := by
  classical
  obtain ⟨w, hw, hfw⟩ := hw
  intro z hz hfz
  let U : Set (ι → ℂ) := univ.pi fun i => Metric.ball (0 : ℂ) (radii i)
  have hmem (x : ι → ℂ) : x ∈ U ↔ ∀ i, ‖x i‖ < radii i := by
    simp [U, Set.mem_pi]
  have hUopen : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ => Metric.isOpen_ball
  have hUconv : Convex ℝ U := convex_pi fun {_} _ => convex_ball _ _
  let L : ℂ → (ι → ℂ) := fun t => t • (w - z) + z
  let V : Set ℂ := L ⁻¹' U
  have hL : Differentiable ℂ L := (differentiable_id.smul_const (w - z)).add_const z
  have hVopen : IsOpen V := hUopen.preimage hL.continuous
  have hVconv : Convex ℝ V := by
    let L₀ : ℂ →L[ℝ] (ι → ℂ) :=
      ((ContinuousLinearMap.id ℂ ℂ).smulRight (w - z)).restrictScalars ℝ
    change Convex ℝ ((fun t : ℂ => L₀ t + z) ⁻¹' U)
    exact (hUconv.translate_preimage_left z).linear_preimage L₀.toLinearMap
  have hL0 : L 0 = z := by simp [L]
  have hL1 : L 1 = w := by simp [L]
  have h0 : (0 : ℂ) ∈ V := by
    change L 0 ∈ U
    rw [hL0]
    exact (hmem z).mpr hz
  have h1 : (1 : ℂ) ∈ V := by
    change L 1 ∈ U
    rw [hL1]
    exact (hmem w).mpr hw
  have hlim := (tendstoLocallyUniformlyOn_evaluateBits hC).comp L
    (mapsTo_univ L V) hL.continuous.continuousOn
  have hhol : ∀ᶠ j in p, DifferentiableOn ℂ (evaluateBits (C j) ∘ L) V :=
    Eventually.of_forall fun j => ((differentiable_bitEvaluation (C j)).comp hL).differentiableOn
  have hnz : ∀ᶠ j in p, ∀ t ∈ V, (evaluateBits (C j) ∘ L) t ≠ 0 :=
    hS.mono fun _ hj t ht => hj (L t) ((hmem (L t)).mp ht)
  rcases hurwitzOn hVopen hVconv.isPreconnected hlim hhol hnz with heq | hne
  · apply hfw
    exact by simpa only [Function.comp_apply, hL1, Pi.zero_apply] using (heq h1)
  · exact hne 0 h0 (by simpa only [Function.comp_apply, hL0] using hfz)

/-- A nonzero coefficient table has a nonzero value in every positive-radius polydisk.
Evaluate at a half-radius indicator of a support of minimum cardinality. -/
theorem exists_ne_zero_evaluateBits {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : (ι → Fin 2) → ℂ) (hc : c ≠ 0) (radii : ι → ℝ) (hr : ∀ i, 0 < radii i) :
    ∃ z : ι → ℂ, (∀ i, ‖z i‖ < radii i) ∧ evaluateBits c z ≠ 0 := by
  classical
  let support (b : ι → Fin 2) := Finset.univ.filter fun i => b i = 1
  have hsome : ∃ b, c b ≠ 0 := by
    by_contra! he
    exact hc (funext he)
  have hsize : ∃ k : ℕ, ∃ b, (support b).card = k ∧ c b ≠ 0 := by
    obtain ⟨b, hb⟩ := hsome
    exact ⟨_, b, rfl, hb⟩
  obtain ⟨b, hbcard, hb⟩ := Nat.find_spec hsize
  let z : ι → ℂ := fun i => if i ∈ support b then (↑(radii i / 2) : ℂ) else 0
  have hz (i : ι) : ‖z i‖ < radii i := by
    by_cases hi : i ∈ support b
    · simpa only [z, ite_eq_left hi, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos (hr i))] using half_lt_self (hr i)
    · simpa only [z, ite_eq_right hi, norm_zero] using hr i
  refine ⟨z, hz, ?_⟩
  rw [evaluateBits_eq_filtered, Finset.sum_eq_single b]
  · change c b * (support b).prod z ≠ 0
    exact mul_ne_zero hb (Finset.prod_ne_zero_iff.mpr fun i hi => by
      simp only [ite_eq_left hi, Complex.ofReal_ne_zero]
      exact (half_pos (hr i)).ne')
  · intro d _ hdb
    change c d * (support d).prod z = 0
    by_cases hd : support d ⊆ support b
    · have hne : support d ≠ support b := by
        intro hs
        apply hdb
        funext i
        have hi : d i = 1 ↔ b i = 1 := by
          simpa only [support, Finset.mem_filter, Finset.mem_univ, true_and]
            using (Finset.ext_iff.mp hs i)
        have hcases : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
        rcases hcases (d i) with hd' | hd' <;> rcases hcases (b i) with hb' | hb' <;>
          simp_all
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hd, hne⟩)
      rw [hbcard] at hlt
      have hcd : c d = 0 := by
        by_contra hcd
        exact (Nat.not_lt_of_ge (Nat.find_min' hsize ⟨d, rfl, hcd⟩)) hlt
      rw [hcd, zero_mul]
    · obtain ⟨i, hi, hib⟩ := Finset.not_subset.mp hd
      rw [Finset.prod_eq_zero hi (by simp only [ite_eq_right hib]), mul_zero]
  · simp

/-- Entrywise convergence of fixed occupation matrices transfers kernel stability when
the limit matrix is nonzero and all slot radii are positive. -/
theorem bitStable_kernelCoefficients_of_tendsto_entries {α : Type*}
    {p : Filter α} [p.NeBot] {n l : ℕ}
    {A : α → Matrix (Occupation n) (Occupation l) ℂ}
    {B : Matrix (Occupation n) (Occupation l) ℂ} {radii : Fin n ⊕ Fin l → ℝ}
    (hr : ∀ i, 0 < radii i)
    (hA : ∀ y x, Tendsto (fun j => A j y x) p (𝓝 (B y x)))
    (hS : ∀ᶠ j in p, bitStable radii (kernelCoefficients (A j))) (hB : B ≠ 0) :
    bitStable radii (kernelCoefficients B) := by
  have hc : kernelCoefficients B ≠ 0 := by
    intro he
    apply hB
    ext y x
    exact congrFun he (Sum.elim y x)
  exact bitStable_of_tendsto_coefficients
    (fun b => hA (b ∘ Sum.inl) (b ∘ Sum.inr)) hS
    (exists_ne_zero_evaluateBits _ hc radii hr)

/-- The entrywise closure also consumes matrix convergence in the usual product topology. -/
theorem bitStable_kernelCoefficients_of_tendsto {α : Type*}
    {p : Filter α} [p.NeBot] {n l : ℕ}
    {A : α → Matrix (Occupation n) (Occupation l) ℂ}
    {B : Matrix (Occupation n) (Occupation l) ℂ} {radii : Fin n ⊕ Fin l → ℝ}
    (hr : ∀ i, 0 < radii i) (hA : Tendsto A p (𝓝 B))
    (hS : ∀ᶠ j in p, bitStable radii (kernelCoefficients (A j))) (hB : B ≠ 0) :
    bitStable radii (kernelCoefficients B) := by
  apply bitStable_kernelCoefficients_of_tendsto_entries hr _ hS hB
  intro y x
  have hrow : Tendsto (fun j => A j y) p (𝓝 (B y)) := tendsto_pi_nhds.mp hA y
  exact tendsto_pi_nhds.mp hrow x

end LeeYang6920
