module

public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Landau.Experiment

@[expose] public section

/-! The recorded processes have the desired one-time laws. They satisfy
a fourth-moment Kolmogorov estimate on every bounded time interval. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


namespace Experiment
variable [NeZero d] (E : Experiment d)

theorem path_law (M : Model d) (ht : 0 ≤ t) :
    E.P.map (E.path M t) = M.sys.curve (Measure.dirac M.start) 1 t := by
  have := M.sys.curve_prob (μ := Measure.dirac M.start) 1 t
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro φ
  have hp : Continuous (fun x => φ x) := φ.continuous
  have hc : HasCompactSupport (fun x => φ x) := φ.2
  obtain ⟨B,hb⟩ := hc.exists_bound_of_continuous hp
  have hh := E.convergence ((M.cylinder t).comp hp) (fun r => hb (M.value t r))
  have hu := M.control.test_limit (dirac_second M.start) zero_lt_one ht hp hc
  rw [integral_map (E.path_meas M t).aemeasurable hp.aestronglyMeasurable]
  refine tendsto_nhds_unique hh (hu.congr fun n => ?_)
  rw [pairing,← M.sys.sample_law,integral_map (iterate_past _ _ _).meas.aemeasurable
    hp.aestronglyMeasurable]
  rfl

theorem initial (M : Model d) : ∀ᵐ w ∂E.P, E.path M 0 w = M.start := by
  have hh : ∀ᵐ x ∂E.P.map (E.path M 0), x = M.start := by
    rw [E.path_law M le_rfl,System.curve_zero]
    rw [ae_dirac_eq]
    exact (show M.start = M.start from rfl)
  exact ae_of_ae_map (E.path_meas M 0).aemeasurable hh

theorem noise_zero (a : Channel d) : ∀ᵐ w ∂E.P, E.noise a 0 w = 0 := by
  filter_upwards [E.initial (meter a)] with w hw
  exact congrFun hw 0

theorem increment (M : Model d) {T C : ℝ} (hg : M.sys.Growth C T)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (i : Fin d) :
    Integrable (fun w => (E.path M t w i - E.path M s w i)^4) E.P ∧
      (∫ w, (E.path M t w i - E.path M s w i)^4 ∂E.P) ≤
        incrementBound C T M.start * (t-s)^2 := by
  have hf : Cylinder (fun r => (M.value t r i - M.value s r i)^4) :=
    ((Cylinder.coord (M,t,i)).sub (Cylinder.coord (M,s,i))).comp
      (T := fun x : ℝ => x ^ 4) (by fun_prop)
  have hl := (((grid_limit zero_lt_one (hs.trans hst)).sub
    (grid_limit zero_lt_one hs)).pow 2).const_mul (incrementBound C T M.start)
  apply E.bound hf (fun _ => by positivity) hl
  refine Eventually.of_forall fun n => ?_
  have hp := ((M.past n s).mono (tick_mono n hst)).pair (M.past n t)
  exact ⟨(hp.comp fun p => (p.2 i-p.1 i)^4).int,
    hg.increment_coord M.start (mesh_pos zero_lt_one _) (mesh_one n)
      (tick_mono n hst) ((tick_lower n (hs.trans hst)).trans ht) i⟩

theorem second_increment (M : Model d) {T C : ℝ} (hg : M.sys.Growth C T)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    Integrable (fun w => r2 (E.path M t w - E.path M s w)) E.P ∧
      (∫ w, r2 (E.path M t w - E.path M s w) ∂E.P) ≤
        (1+incrementBound C T M.start) * (t-s) := by
  have hf : Cylinder (fun r => r2 (M.value t r - M.value s r)) :=
    ((M.cylinder t).sub (M.cylinder s)).comp (T := r2) smooth_r2.continuous
  have hl := ((grid_limit zero_lt_one (hs.trans hst)).sub
    (grid_limit zero_lt_one hs)).const_mul (1+incrementBound C T M.start)
  refine E.bound hf (fun r => r2_nonneg (M.value t r - M.value s r)) hl ?_
  refine Eventually.of_forall fun n => ?_
  have hp := ((M.past n s).mono (tick_mono n hst)).pair (M.past n t)
  change Integrable (fun w => r2 (M.approx n t w - M.approx n s w)) (toss d) ∧
    (∫ w, r2 (M.approx n t w - M.approx n s w) ∂toss d) ≤ _
  constructor
  · exact (hp.comp fun p => r2 (p.2-p.1)).int
  exact hg.increment_second M.start (mesh_pos zero_lt_one n) (mesh_one n)
    (tick_mono n hst) ((tick_lower n (hs.trans hst)).trans ht)

def ContinuousPaths : Prop :=
  ∀ (M : Model d) (w : Records d), ContinuousOn (fun t => E.path M t w) (Ici 0)

end Experiment

end
end Landau.Velocity.Walk
