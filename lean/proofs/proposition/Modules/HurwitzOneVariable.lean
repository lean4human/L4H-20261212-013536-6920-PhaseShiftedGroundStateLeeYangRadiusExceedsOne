import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

open Set Filter
open scoped Topology

namespace LeeYang6920

/-- Hurwitz's zero-free closure on an open preconnected subset of the complex line. -/
theorem hurwitzOn {α : Type*} {p : Filter α} [p.NeBot]
    {U : Set ℂ} (hU : IsOpen U) (hconn : IsPreconnected U)
    {F : α → ℂ → ℂ} {f : ℂ → ℂ} (hlim : TendstoLocallyUniformlyOn F f p U)
    (hhol : ∀ᶠ j in p, DifferentiableOn ℂ (F j) U)
    (hnz : ∀ᶠ j in p, ∀ z ∈ U, F j z ≠ 0) :
    EqOn f 0 U ∨ ∀ z ∈ U, f z ≠ 0 := by
  classical
  have ha : AnalyticOnNhd ℂ f U := (hlim.differentiableOn hhol hU).analyticOnNhd hU
  by_cases hz : ∃ z ∈ U, f z = 0
  · obtain ⟨z, hzU, hfz⟩ := hz
    rcases (ha z hzU).eventually_eq_zero_or_eventually_ne_zero with hzero | hisolated
    · exact Or.inl (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hzU hzero)
    · have hpunct : ∀ᶠ w in 𝓝 z, w ∈ ({z} : Set ℂ)ᶜ → f w ≠ 0 :=
        eventually_nhdsWithin_iff.mp hisolated
      have hnear : ∀ᶠ w in 𝓝 z, w ∈ U ∧ (w ≠ z → f w ≠ 0) := by
        filter_upwards [hU.mem_nhds hzU, hpunct] with w hwU hwf
        exact ⟨hwU, fun hne => hwf (by
          simpa only [mem_compl_iff, mem_singleton_iff] using hne)⟩
      obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.mp hnear
      let r := R / 2
      have hr : 0 < r := half_pos hR
      have hrR : r < R := half_lt_self hR
      have hk : Metric.closedBall z r ⊆ U :=
        fun w hw => (hball w (Metric.closedBall_subset_ball hrR hw)).1
      have hfs : ∀ w ∈ Metric.sphere z r, f w ≠ 0 := by
        intro w hw
        have hne : w ≠ z := by
          intro he
          subst w
          exact hr.ne' (by simpa only [dist_self] using (Metric.mem_sphere.mp hw).symm)
        exact (hball w (Metric.closedBall_subset_ball hrR
          (Metric.sphere_subset_closedBall hw))).2 hne
      obtain ⟨δ, hδ, hδf⟩ := (isCompact_sphere z r).exists_forall_le'
        (ha.continuousOn.norm.mono (Metric.sphere_subset_closedBall.trans hk))
        (fun w hw => norm_pos_iff.mpr (hfs w hw))
      have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hlim
        (Metric.closedBall z r) hk (isCompact_closedBall z r)
      have habsurd : ∀ᶠ j in p, False := by
        filter_upwards [hhol, hnz,
          Metric.tendstoUniformlyOn_iff.mp hunif (δ / 2) (half_pos hδ)]
          with j hjhol hjnz hjclose
        have hsphere : ∀ w ∈ Metric.sphere z r, δ / 2 ≤ ‖F j w‖ := by
          intro w hw
          have hc := hjclose w (Metric.sphere_subset_closedBall hw)
          rw [dist_eq_norm] at hc
          have hd := norm_sub_norm_le (f w) (F j w)
          linarith [hδf w hw]
        have hd : DiffContOnCl ℂ (F j) (Metric.ball z r) :=
          ⟨hjhol.mono (Metric.ball_subset_closedBall.trans hk),
            hjhol.continuousOn.mono (Metric.closure_ball_subset_closedBall.trans hk)⟩
        have hdi := hd.inv fun w hw => hjnz w (hk (Metric.closure_ball_subset_closedBall hw))
        have hfront : ∀ w ∈ frontier (Metric.ball z r), ‖((F j)⁻¹) w‖ ≤ (δ / 2)⁻¹ := by
          intro w hw
          change ‖(F j w)⁻¹‖ ≤ _
          rw [norm_inv]
          exact inv_anti₀ (half_pos hδ) (hsphere w (Metric.frontier_ball_subset_sphere hw))
        have hic := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdi
          hfront (subset_closure (Metric.mem_ball_self hr))
        change ‖(F j z)⁻¹‖ ≤ (δ / 2)⁻¹ at hic
        rw [norm_inv] at hic
        have hlower := (inv_le_inv₀ (norm_pos_iff.mpr (hjnz z hzU)) (half_pos hδ)).mp hic
        have hupper := hjclose z (Metric.mem_closedBall_self hr.le)
        rw [hfz, dist_eq_norm, zero_sub, norm_neg] at hupper
        exact (not_lt_of_ge hlower) hupper
      obtain ⟨_, hfalse⟩ := habsurd.exists
      exact hfalse.elim
  · exact Or.inr fun z hzU hfz => hz ⟨z, hzU, hfz⟩

end LeeYang6920
