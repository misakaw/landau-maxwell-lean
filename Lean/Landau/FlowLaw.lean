module

public import Landau.SampleFlow

@[expose] public section

/-! Law of the affine realization with an arbitrary initial measure,
proved by integrating the finite walk against that initial measure
before passage to the limit. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


variable {μ : Measure (Space d)} {S : System d} {φ : Space d → ℝ} {B : ℝ}

theorem System.sample_start_cont (S : System d) (δ : ℝ) (k : ℕ) (w : Seed d) :
    Continuous (fun z => S.sample δ z k w) := by
  induction k with
  | zero => exact continuous_id
  | succ k ih => exact (S.jump_cont δ (k*δ) (w k)).comp ih

theorem System.average_continuous (S : System d) (δ t : ℝ) (hf : Continuous φ) :
    Continuous (S.average δ t φ) := by
  unfold System.average uniform
  exact continuous_const.mul (continuous_finsetSum _ fun i _ => hf.comp (S.jump_cont δ t i))

variable [NeZero d] [IsProbabilityMeasure μ]

theorem System.average_le (S : System d) (δ t : ℝ)
    (hb : ∀ x, ‖φ x‖ ≤ B) (x : Space d) : ‖S.average δ t φ x‖ ≤ B := by
  rw [Real.norm_eq_abs,System.average]
  exact (uniform_abs _).trans (uniform_le fun i => by simpa using hb (S.jump δ t i x))

theorem System.sample_test (S : System d) (k : ℕ) (δ : ℝ)
    (hf : Continuous φ) (hb : ∀ x, ‖φ x‖ ≤ B) :
    (∫ w, (∫ z, φ (S.sample δ z k w) ∂μ) ∂toss d) =
      pairing (S.law μ δ k) φ := by
  induction k generalizing φ with
  | zero =>
    change (∫ _w, (∫ z, φ z ∂μ) ∂toss d) = ∫ z, φ z ∂μ
    simp
  | succ k ih =>
    let F (w : Seed d) (a : Event d) (z : Space d) := φ (S.step δ k a (S.sample δ z k w))
    let H (w : Seed d) (a : Event d) := ∫ z, F w a z ∂μ
    have hp : Past k H := by
      intro w v he
      ext a
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      exact congrArg (fun y => φ (S.step δ k a y)) ((iterate_past (S.step δ) z k) w v he)
    have hi (w : Seed d) (a : Event d) : Integrable (F w a) μ :=
      (integrable_const B).mono'
        ((hf.comp (S.jump_cont _ _ _)).comp (S.sample_start_cont _ _ _)).aestronglyMeasurable
        (ae_of_all _ fun z => hb _)
    change (∫ w, H w (w k) ∂toss d) = _
    rw [hp.average,S.test_step hf hb,← ih (S.average_continuous _ _ hf) (S.average_le _ _ hb)]
    apply integral_congr_ae
    refine ae_of_all _ fun w => ?_
    change uniform (H w) = ∫ z, uniform (fun i => F w i z) ∂μ
    rw [uniform]
    simp only [uniform,integral_const_mul,integral_finsetSum _ (fun a _ => hi w a)]
    rfl

omit [NeZero d] in
theorem frame_test (ha : S.Affine) (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (t : ℝ) (hf : Continuous φ) (hb : ∀ x, ‖φ x‖ ≤ B) :
    Cylinder (fun r => ∫ z, φ (evalFrame (ha.readFrame t r) z) ∂μ) := by
  have hc : Continuous (fun A : Frame d => ∫ z, φ (evalFrame A z) ∂μ) :=
    continuous_of_dominated (F := fun A z => φ (evalFrame A z))
      (fun A => (hf.comp (evalFrame_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      (fun A => ae_of_all _ fun z => hb _) (integrable_const B) (ae_of_all _ fun z =>
        hf.comp (evalFrame_cont.comp (continuous_id.prodMk continuous_const)))
  exact (ha.frame_cylinder t).comp hc

theorem Experiment.flow_law (E : Experiment d) (ha : S.Affine)
    (hμ : SecondMoments μ) (ht : 0 ≤ t) :
    (E.P.prod μ).map (E.flow ha t) = S.curve μ 1 t := by
  have := S.curve_prob (μ := μ) 1 t
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have hf : Continuous (fun x => f x) := f.continuous
  have hk : HasCompactSupport (fun x => f x) := f.2
  obtain ⟨C,hb⟩ := hk.exists_bound_of_continuous hf
  have hi : Integrable (fun p => f (E.flow ha t p)) (E.P.prod μ) :=
    (integrable_const C).mono' (hf.measurable.comp (E.flow_meas ha t)).aestronglyMeasurable
      (ae_of_all _ fun _ => hb _)
  have hh := E.convergence (frame_test ha μ t hf hb) (C := C) (by
    intro r
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun z => f (evalFrame (ha.readFrame t r) z)) (ae_of_all _ fun z => hb _))
  have hu := ha.controlled.test_limit hμ zero_lt_one ht hf hk
  rw [integral_map (E.flow_meas ha t).aemeasurable hf.aestronglyMeasurable,integral_prod _ hi]
  refine tendsto_nhds_unique hh (hu.congr fun n => ?_)
  simp_rw [ha.frame_sample]
  exact (S.sample_test (μ := μ) (tick n t) (mesh 1 n) hf hb).symm

end
end Landau.Velocity.Walk
