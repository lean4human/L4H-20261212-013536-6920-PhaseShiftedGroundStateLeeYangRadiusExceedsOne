import KernelComposition
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FunProp

open scoped BigOperators ComplexConjugate

namespace LeeYang6920

private theorem disk_norm_bound {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hn : ∀ w : ℂ, ‖w‖ ≤ 1 → g w ≠ 0)
    (hs : ∀ w : ℂ, ‖w‖ = 1 → ‖f w / g w‖ ≤ 1)
    {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖f w / g w‖ ≤ 1 := by
  have hclosure : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall 0 1 :=
    closure_ball 0 one_ne_zero
  have hd : DifferentiableOn ℂ (fun z => f z / g z) (closure (Metric.ball 0 1)) := by
    change DifferentiableOn ℂ (f / g) (closure (Metric.ball 0 1))
    refine DifferentiableOn.div hf.differentiableOn hg.differentiableOn (fun z hz => hn z ?_)
    exact mem_closedBall_zero_iff.mp (hclosure ▸ hz)
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    hd.diffContOnCl (fun z hz => hs z ?_) ?_
  · have hsp := Metric.frontier_ball_subset_sphere hz
    simpa [Metric.mem_sphere] using hsp
  · rw [hclosure]
    exact mem_closedBall_zero_iff.mpr hw

private def gateDen (a b : ℝ) (h v x y : ℂ) : ℂ :=
  a + (b : ℂ) * v * y + conj h * x * y

private def gateNum (a b : ℝ) (h v x y : ℂ) : ℂ :=
  (a : ℂ) * v * x * y + (b : ℂ) * x + h * v

private theorem gateDen_ne_zero {a b : ℝ} {h v x y : ℂ}
    (hb : 0 ≤ b) (ha : b + ‖h‖ < a) (hv : ‖v‖ ≤ 1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    gateDen a b h v x y ≠ 0 := by
  have ha₀ : 0 ≤ a := le_of_lt ((add_nonneg hb (norm_nonneg h)).trans_lt ha)
  have hvy : ‖v‖ * ‖y‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_right hv (norm_nonneg y)).trans (by simpa only [one_mul] using hy)
  have hxy : ‖x‖ * ‖y‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_right hx (norm_nonneg y)).trans (by simpa only [one_mul] using hy)
  have hrest : ‖(b : ℂ) * v * y + conj h * x * y‖ ≤ b + ‖h‖ := by
    apply (norm_add_le _ _).trans
    simp only [Complex.norm_mul, Complex.norm_of_nonneg hb, Complex.norm_conj]
    have h₁ := mul_le_mul_of_nonneg_left hvy hb
    have h₂ := mul_le_mul_of_nonneg_left hxy (norm_nonneg h)
    rw [← mul_assoc, mul_one] at h₁ h₂
    exact add_le_add h₁ h₂
  intro hz
  have he : (a : ℂ) = -((b : ℂ) * v * y + conj h * x * y) := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [gateDen, ← add_assoc] using hz
  have hn := congrArg norm he
  rw [Complex.norm_of_nonneg ha₀, norm_neg] at hn
  exact (not_lt_of_ge (hn.trans_le hrest)) ha

private theorem gateNum_torus (a b : ℝ) (h v x y : ℂ)
    (hv : ‖v‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    gateNum a b h v x y = v * x * y * conj (gateDen a b h v x y) := by
  have uv : v * conj v = 1 := by rw [Complex.mul_conj', hv]; norm_num
  have ux : x * conj x = 1 := by rw [Complex.mul_conj', hx]; norm_num
  have uy : y * conj y = 1 := by rw [Complex.mul_conj', hy]; norm_num
  simp only [gateNum, gateDen, map_add, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  calc
    _ = (a : ℂ) * v * x * y + (b : ℂ) * x * (v * conj v) * (y * conj y) +
        h * v * (x * conj x) * (y * conj y) := by rw [uv, ux, uy]; ring
    _ = _ := by ring

private theorem gate_ratio_closed {a b : ℝ} {h : ℂ} (hb : 0 ≤ b) (ha : b + ‖h‖ < a) :
    ∀ v x y : ℂ, ‖v‖ ≤ 1 → ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ‖gateNum a b h v x y / gateDen a b h v x y‖ ≤ 1 := by
  have torus (v x y : ℂ) (hv : ‖v‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
      ‖gateNum a b h v x y / gateDen a b h v x y‖ ≤ 1 := by
    rw [gateNum_torus a b h v x y hv hx hy]
    simp only [Complex.norm_div, Complex.norm_mul, Complex.norm_conj, hv, hx, hy, one_mul]
    exact div_self_le_one ‖gateDen a b h v x y‖
  have extendV (v x y : ℂ) (hv : ‖v‖ ≤ 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
      ‖gateNum a b h v x y / gateDen a b h v x y‖ ≤ 1 := by
    exact disk_norm_bound (f := fun z => gateNum a b h z x y) (g := fun z => gateDen a b h z x y)
      (by unfold gateNum; fun_prop) (by unfold gateDen; fun_prop)
      (fun z hz => gateDen_ne_zero hb ha hz hx.le hy.le)
      (fun z hz => torus z x y hz hx hy) hv
  have extendX (v x y : ℂ) (hv : ‖v‖ ≤ 1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ = 1) :
      ‖gateNum a b h v x y / gateDen a b h v x y‖ ≤ 1 := by
    exact disk_norm_bound (f := fun z => gateNum a b h v z y) (g := fun z => gateDen a b h v z y)
      (by unfold gateNum; fun_prop) (by unfold gateDen; fun_prop)
      (fun z hz => gateDen_ne_zero hb ha hv hz hy.le)
      (fun z hz => extendV v z y hv hz hy) hx
  intro v x y hv hx hy
  exact disk_norm_bound (f := fun z => gateNum a b h v x z) (g := fun z => gateDen a b h v x z)
    (by unfold gateNum; fun_prop) (by unfold gateDen; fun_prop)
    (fun z hz => gateDen_ne_zero hb ha hv hx hz)
    (fun z hz => extendX v x z hv hx hz) hy

/-- The undamped gate polynomial is zero-free with the first coordinate open and the rest closed. -/
theorem eulerTwoSitePolynomial_ne_zero {a b : ℝ} {h : ℂ}
    (hb : 0 ≤ b) (ha : b + ‖h‖ < a) {u v x y : ℂ}
    (hu : ‖u‖ < 1) (hv : ‖v‖ ≤ 1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    (a : ℂ) * (1 + u * v * x * y) + (b : ℂ) * (u * x + v * y) +
      (h * u * v + conj h * x * y) ≠ 0 := by
  have hd := gateDen_ne_zero hb ha hv hx hy
  have hq := gate_ratio_closed hb ha v x y hv hx hy
  have hn : ‖u * (gateNum a b h v x y / gateDen a b h v x y)‖ < 1 := by
    rw [Complex.norm_mul]
    calc
      _ ≤ ‖u‖ * 1 := mul_le_mul_of_nonneg_left hq (norm_nonneg u)
      _ < 1 := by simpa only [mul_one] using hu
  have hf : (1 + u * (gateNum a b h v x y / gateDen a b h v x y)) ≠ 0 := by
    intro he
    have hm := congrArg norm (eq_neg_of_add_eq_zero_right he)
    rw [norm_neg, norm_one] at hm
    exact (ne_of_lt hn) hm
  convert mul_ne_zero hd hf using 1
  have hh := div_mul_cancel₀ (gateNum a b h v x y) hd
  calc
    _ = gateDen a b h v x y + u * gateNum a b h v x y := by unfold gateDen gateNum; ring
    _ = _ := by
      rw [mul_add, mul_one, mul_comm (gateDen a b h v x y), mul_assoc, hh]

/-- The row 11, column 00 entry is h, in the phase convention of the frozen target. -/
def eulerTwoSiteMatrix (a b : ℝ) (h : ℂ) : Matrix (Occupation 2) (Occupation 2) ℂ :=
  Matrix.of fun row col =>
    (if row 0 = col 0 ∧ row 1 = col 1 then if row 0 = row 1 then (a : ℂ) else (b : ℂ) else 0) +
    (if row 0 = 1 ∧ row 1 = 1 ∧ col 0 = 0 ∧ col 1 = 0 then h else 0) +
    (if row 0 = 0 ∧ row 1 = 0 ∧ col 0 = 1 ∧ col 1 = 1 then conj h else 0)

theorem kernelPolynomial_eulerTwoSiteMatrix (a b : ℝ) (h : ℂ) (w z : Fin 2 → ℂ) :
    kernelPolynomial (eulerTwoSiteMatrix a b h) w z =
      (a : ℂ) * (1 + w 0 * w 1 * z 0 * z 1) + (b : ℂ) * (w 0 * z 0 + w 1 * z 1) +
        (h * w 0 * w 1 + conj h * z 0 * z 1) := by
  rw [kernelPolynomial_expansion]
  simp only [Finset.prod_filter]
  rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp
    (fun row => ∑ col : Occupation 2,
      eulerTwoSiteMatrix a b h row col * (∏ i, if row i = 1 then w i else 1) *
        (∏ i, if col i = 1 then z i else 1))]
  simp_rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp
    (fun col => eulerTwoSiteMatrix a b h _ col * _ * (∏ i, if col i = 1 then z i else 1))]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.prod_univ_two, eulerTwoSiteMatrix,
    Matrix.of_apply, finTwoArrowEquiv]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem bitStable_eulerTwoSiteMatrix {a b : ℝ} {h : ℂ} (hb : 0 ≤ b) (ha : b + ‖h‖ < a) :
    bitStable (fun _ => 1) (kernelCoefficients (eulerTwoSiteMatrix a b h)) := by
  intro z hz
  have he : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by
    funext i
    cases i <;> rfl
  rw [← he]
  change kernelPolynomial (eulerTwoSiteMatrix a b h) (z ∘ Sum.inl) (z ∘ Sum.inr) ≠ 0
  rw [kernelPolynomial_eulerTwoSiteMatrix]
  exact eulerTwoSitePolynomial_ne_zero hb ha (hz (.inl 0)) (hz (.inl 1)).le
    (hz (.inr 0)).le (hz (.inr 1)).le

/-- The exact real time step and phase used in the undamped Euler gate. -/
noncomputable def phaseEulerTwoSite (t s θ : ℝ) : Matrix (Occupation 2) (Occupation 2) ℂ :=
  let J := (1 + s ^ 2) / 4
  eulerTwoSiteMatrix (1 + t * J) (1 - t * J) ((↑(t * s) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))

theorem bitStable_phaseEulerTwoSite {t s θ : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (hs₁ : s < 1)
    (hstep : t * ((1 + s ^ 2) / 4) ≤ 1) :
    bitStable (fun _ => 1) (kernelCoefficients (phaseEulerTwoSite t s θ)) := by
  unfold phaseEulerTwoSite
  apply bitStable_eulerTwoSiteMatrix (sub_nonneg.mpr hstep)
  rw [Complex.norm_mul, Complex.norm_of_nonneg (mul_nonneg ht.le hs),
    Complex.norm_exp_ofReal_mul_I, mul_one]
  have hmargin : 0 < t * (1 - s) ^ 2 / 2 := by positivity
  nlinarith only [hmargin]

end LeeYang6920
