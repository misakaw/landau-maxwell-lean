module

public import Landau.MollifierLimit

@[expose] public section

/-! Compactness from weak test limits, local translation estimates and a tight tail. -/

namespace Landau.Velocity.LocalLimit
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 520000

variable {d : ℕ} {C B R ε : ℝ} {f g u : Space d → ℝ}

variable {ι : Type*} {l : Filter ι} {F G : ι → Space d → ℝ}

theorem Control.sandwich {K : Space d → ℝ} (hk : Kernel K R)
    (hf : Control f C) (hg : Control g C) (hc : 0 ≤ C) (B : ℝ) :
    ballGap B f g ≤ 2*C*R + ballGap B (average K f) (average K g) := by
  have h₁ := hk.average_integrable hf.integrable hf.meas hf.shifts hc
  have h₂ := hk.average_integrable hg.integrable hg.meas hg.shifts hc
  have ha := ball_le B hf.integrable h₁
  rw [gap_comm] at ha
  have hb := ball_le B h₂ hg.integrable
  linarith only [ball_triangle B hf.integrable h₁ hg.integrable,
    ball_triangle B h₁ h₂ hg.integrable,ha,hb,
    hk.error hf.integrable hf.meas hf.shifts hc,hk.error hg.integrable hg.meas hg.shifts hc]

theorem TestLimits.ball_cauchy [l.IsCountablyGenerated] (ht : TestLimits l F)
    (hf : ∀ᶠ i in l, Control (F i) C) (hc : 0 ≤ C) (B : ℝ) (he : 0 < ε) :
    ∀ᶠ z : ι × ι in l ×ˢ l, ballGap B (F z.1) (F z.2) < ε := by
  let R := ε / (4*(C+1))
  have hr : 0 < R := by unfold R; positivity
  have hb : 2*C*R < ε/2 := by
    have hm : R * (4*(C+1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨K,hk⟩ := kernel_exists d hr
  filter_upwards [(hk.ball_limit hf ht B).eventually_lt_const (half_pos he),hf.prod_mk hf]
    with z hz h
  exact (Control.sandwich hk h.1 h.2 hc B).trans_lt
    ((add_lt_add hb hz).trans_eq (add_halves ε))

structure Moment (f : Space d → ℝ) (M : ℝ) : Prop extends Density f where
  second : Integrable (fun x => f x * r2 x)
  bound : (∫ x, f x * r2 x) ≤ M

variable {M : ℝ}

theorem Moment.tail (h : Moment f M) (hr : 0 < R) :
    (∫ x in (Metric.closedBall (0:Space d) R)ᶜ, f x) ≤ M/R^2 := by
  let S := (Metric.closedBall (0:Space d) R)ᶜ
  rw [le_div_iff₀ (by positivity : 0 < R^2),← integral_mul_const]
  refine le_trans ?_ ((setIntegral_le_integral (s := S) h.second (ae_of_all _ fun x =>
    mul_nonneg (h.nonneg x) (r2_nonneg _))).trans h.bound)
  apply setIntegral_mono_on (h.integrable.mul_const _).integrableOn h.second.integrableOn
    measurableSet_closedBall.compl
  intro x hx
  rw [mem_compl_iff,Metric.mem_closedBall,dist_zero_right,not_le] at hx
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hr.le hx.le 2).trans (Walk.norm_sq x))
    (h.nonneg x)

theorem Moment.split (hf : Moment f M) (hg : Moment g M) (hr : 0 < R) :
    gap f g ≤ ballGap R f g + (M/R^2 + M/R^2) := by
  let S := Metric.closedBall (0 : Space d) R
  rw [gap,← integral_add_compl (s := S) measurableSet_closedBall (hf.integrable.sub' hg.integrable).abs]
  refine add_le_add le_rfl ?_
  apply le_trans _ (add_le_add (hf.tail hr) (hg.tail hr))
  rw [← integral_add hf.integrable.integrableOn hg.integrable.integrableOn]
  refine integral_mono (hf.integrable.sub' hg.integrable).abs.integrableOn
    (hf.integrable.integrableOn.add hg.integrable.integrableOn) (fun x => ?_)
  have ht := abs_sub_le (f x) 0 (g x)
  rw [sub_zero,zero_sub,abs_neg,abs_of_nonneg (hf.nonneg _),abs_of_nonneg (hg.nonneg _)] at ht
  exact ht

def AgreesLocally (l : Filter ι) (F G : ι → Space d → ℝ) :=
  ∀ B : ℝ, ∀ᶠ i in l, EqOn (F i) (G i) (Metric.closedBall (0:Space d) B)

theorem TestLimits.cauchy [l.IsCountablyGenerated] (ht : TestLimits l F)
    (hf : ∀ᶠ i in l, Control (F i) C) (hc : 0 ≤ C) (ha : AgreesLocally l F G)
    (hm : ∀ᶠ i in l, Moment (G i) M) (he : 0 < ε) :
    ∀ᶠ z : ι × ι in l ×ˢ l, gap (G z.1) (G z.2) < ε := by
  let R := Real.sqrt ((|M|+1)/(ε/4))
  have hr : 0 < R := by unfold R; positivity
  have hb : M/R^2 < ε/4 := by
    rw [div_lt_iff₀ (by positivity : 0 < R^2)]
    rw [show R^2 = (|M|+1)/(ε/4) by exact Real.sq_sqrt (by positivity),
      mul_div_cancel₀ _ (by positivity : ε/4 ≠ 0)]
    linarith [le_abs_self M]
  filter_upwards [ht.ball_cauchy hf hc R (half_pos he),hm.prod_mk hm,(ha R).prod_mk (ha R)]
    with z hz hm' hh
  have h₁ : ballGap R (G z.1) (G z.2) = ballGap R (F z.1) (F z.2) := by
    refine setIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
    rw [hh.1 hx,hh.2 hx]
  exact (hm'.1.split hm'.2 hr).trans_lt (by rw [h₁]; linarith only [hz,hb])

end
end Landau.Velocity.LocalLimit
