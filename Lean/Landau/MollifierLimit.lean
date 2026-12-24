module

public import Landau.MollifierError

@[expose] public section

/-! A weakly convergent family becomes Cauchy in L¹ on bounded sets
after averaging at any fixed radius. -/

namespace Landau.Velocity.LocalLimit
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 520000

variable {d : ℕ} {C B R ε : ℝ} {f g u : Space d → ℝ}


variable {ι : Type*} {l : Filter ι} {F G : ι → Space d → ℝ} {K : Space d → ℝ}

def TestLimits (l : Filter ι) (F : ι → Space d → ℝ) :=
  ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ →
    ∃ a : ℝ, Tendsto (fun i => ∫ x, F i x * φ x) l (𝓝 a)

structure Control (f : Space d → ℝ) (C : ℝ) : Prop extends Density f where
  meas : Measurable f
  unit : (∫ x, f x) ≤ 1
  shifts : ShiftBound f C

def ballGap (R : ℝ) (f g : Space d → ℝ) :=
  ∫ x in Metric.closedBall (0:Space d) R, |f x-g x|

theorem ball_nonneg (R : ℝ) (f g : Space d → ℝ) : 0 ≤ ballGap R f g :=
  integral_nonneg fun _ => abs_nonneg _

theorem ball_triangle (R : ℝ) (hf : Integrable f) (hg : Integrable g) (hu : Integrable u) :
    ballGap R f u ≤ ballGap R f g + ballGap R g u := by
  unfold ballGap
  rw [← integral_add (hf.sub' hg).abs.integrableOn (hg.sub' hu).abs.integrableOn]
  exact integral_mono (hf.sub' hu).abs.integrableOn
    ((hf.sub' hg).abs.integrableOn.add (hg.sub' hu).abs.integrableOn) (fun _ => abs_sub_le _ _ _)

theorem ball_le (R : ℝ) (hf : Integrable f) (hg : Integrable g) : ballGap R f g ≤ gap f g :=
  setIntegral_le_integral (hf.sub' hg).abs (ae_of_all _ fun _ => abs_nonneg _)

theorem Kernel.ball_limit [l.IsCountablyGenerated] (hk : Kernel K R)
    (hf : ∀ᶠ i in l, Control (F i) C) (ht : TestLimits l F) (B : ℝ) :
    Tendsto (fun z : ι × ι => ballGap B (average K (F z.1)) (average K (F z.2)))
      (l ×ˢ l) (𝓝 0) := by
  obtain ⟨M,hm⟩ := hk.compact.exists_bound_of_continuous hk.cont
  let m := volume.restrict (Metric.closedBall (0 : Space d) B)
  let H := fun z : ι × ι => fun x => |average K (F z.1) x - average K (F z.2) x|
  have hi : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr
    (isCompact_closedBall _ _).measure_lt_top.ne
  have hc (i : ι) (h : Control (F i) C) := hk.average_meas h.meas
  have he : Tendsto (fun z => ∫ x, H z x ∂m) (l ×ˢ l) (𝓝 (∫ _ : Space d, (0:ℝ) ∂m)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => M+M) _ _ (integrable_const _)
    · refine ae_of_all _ fun x => ?_
      obtain ⟨a,ha⟩ := ht _ (hk.test x).1 (hk.test x).2
      have hh := ((ha.comp (tendsto_fst (g := l))).sub (ha.comp (tendsto_snd (f := l)))).abs
      rw [sub_self,abs_zero] at hh
      exact hh
    · filter_upwards [hf.prod_mk hf] with z hz
      exact (continuous_abs.measurable.comp ((hc _ hz.1).sub (hc _ hz.2))).aestronglyMeasurable
    · filter_upwards [hf.prod_mk hf] with z hz
      refine ae_of_all _ fun x => ?_
      dsimp only [H]
      rw [Real.norm_eq_abs,abs_abs,← Real.norm_eq_abs]
      exact (norm_sub_le _ _).trans (add_le_add (average_bound hz.1.toDensity hz.1.unit hm x)
        (average_bound hz.2.toDensity hz.2.unit hm x))
  rw [integral_zero] at he
  exact he

end
end Landau.Velocity.LocalLimit
