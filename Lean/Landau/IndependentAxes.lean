module

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Landau.VectorIndependence
public import Landau.IndependentTools
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.IsGaussianProcess

@[expose] public section

/-! Independence of the complete Cartesian/edge Brownian coordinate processes. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {d : ℕ} [NeZero d]

namespace Experiment
variable (E : Experiment d)

def brownVector (t : ℝ≥0) (w : Records d) : Axis d → ℝ :=
  fun a => E.brown a (t : ℝ) w

@[fun_prop] theorem brownVector_measurable (t : ℝ≥0) : Measurable (E.brownVector t) := by
  apply measurable_pi_iff.mpr
  intro a
  exact E.brown_meas a t

theorem brownVector_eq_vectorStep_zero (t : ℝ≥0) :
    E.brownVector t =ᵐ[E.P] E.vectorStep 0 t := by
  filter_upwards [E.brown_zero] with w hw
  funext a
  simp [brownVector, vectorStep, hw a]

theorem vectorStep_coord_law (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (a : Axis d) :
    E.P.map (fun w => E.vectorStep s t w a) = gaussianReal 0 (t-s).toNNReal := by
  calc
    E.P.map (fun w => E.vectorStep s t w a) =
        (E.P.map (E.vectorStep s t)).map (fun x => x a) := by
          change E.P.map ((fun x => x a) ∘ E.vectorStep s t) = _
          rw [← Measure.map_map (measurable_pi_apply a) (E.vectorStep_measurable s t)]
    _ = (Measure.pi (fun _ : Axis d => gaussianReal 0 (t-s).toNNReal)).map (fun x => x a) :=
      congrArg (fun μ : Measure (Axis d → ℝ) => μ.map (fun x => x a))
        (E.vectorStep_law hs hst)
    _ = gaussianReal 0 (t-s).toNNReal := by
      exact measurePreserving_eval (fun _ : Axis d => gaussianReal 0 (t-s).toNNReal) a |>.map_eq

theorem vectorStep_coords_indep (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    iIndepFun (fun a w => E.vectorStep s t w a) E.P := by
  refine (iIndepFun_iff_map_fun_eq_pi_map (fun a =>
    ((measurable_pi_apply a).comp (E.vectorStep_measurable s t)).aemeasurable)).2 ?_
  calc
    E.P.map (fun w a => E.vectorStep s t w a) = E.P.map (E.vectorStep s t) := rfl
    _ = Measure.pi (fun _ : Axis d => gaussianReal 0 (t-s).toNNReal) :=
      E.vectorStep_law hs hst
    _ = Measure.pi (fun a => E.P.map (fun w => E.vectorStep s t w a)) := by
      congr 1
      funext a
      exact (E.vectorStep_coord_law s t hs hst a).symm

theorem vectorStep_gaussian (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    HasGaussianLaw (E.vectorStep s t) E.P := by
  have hlaw (a : Axis d) : HasLaw (fun w => E.vectorStep s t w a)
      (gaussianReal 0 (t-s).toNNReal) E.P :=
    ⟨((measurable_pi_apply a).comp (E.vectorStep_measurable s t)).aemeasurable,
      E.vectorStep_coord_law s t hs hst a⟩
  have hcoord (a : Axis d) : HasGaussianLaw (fun w => E.vectorStep s t w a) E.P :=
    (hlaw a).hasGaussianLaw
  exact (E.vectorStep_coords_indep s t hs hst).hasGaussianLaw hcoord

theorem brownVector_gaussian (t : ℝ≥0) : HasGaussianLaw (E.brownVector t) E.P := by
  have h := E.vectorStep_gaussian (0 : ℝ) (t : ℝ) (by norm_num) (by positivity)
  exact h.congr (E.brownVector_eq_vectorStep_zero t).symm

def historyBrownAt (s : ℝ) (a : Axis d) (t : ℝ≥0) (ht : (t : ℝ) ≤ s)
    (H : PastTag (d := d) s → ℝ) : ℝ :=
  oriented (fun c => H ⟨(meter c, (t : ℝ), 0), ht⟩) a

theorem history_meas (s : ℝ) : Measurable (E.history s) :=
  measurable_pi_iff.mpr fun p => (measurable_pi_iff.mp E.meas) p.1

theorem historyBrownAt_meas (s : ℝ) (a : Axis d) (t : ℝ≥0) (ht : (t : ℝ) ≤ s) :
    Measurable (historyBrownAt s a t ht) := by
  cases a with
  | inl i =>
      change Measurable (fun H : PastTag (d := d) s → ℝ =>
        Real.sqrt (count d) * H ⟨(meter (.inl i), (t : ℝ), 0), ht⟩)
      exact measurable_const.mul (measurable_pi_apply _)
  | inr p =>
      change Measurable (fun H : PastTag (d := d) s → ℝ =>
        Real.sqrt (count d / 2) *
          (H ⟨(meter (.inr p.1), (t : ℝ), 0), ht⟩ -
            H ⟨(meter (.inr p.1.swap), (t : ℝ), 0), ht⟩))
      exact measurable_const.mul ((measurable_pi_apply _).sub (measurable_pi_apply _))

theorem historyBrownAt_eq (s : ℝ) (a : Axis d) (t : ℝ≥0) (ht : (t : ℝ) ≤ s)
    (w : Records d) :
    historyBrownAt s a t ht (E.history s w) = E.brown a (t : ℝ) w := by
  simp [historyBrownAt, history, brown, noise, driver, Model.value]

def pastStepsFromHistory {n : ℕ} (τ : Fin (n+1) → ℝ≥0) (hτ : Monotone τ)
    (i : Fin n) (H : PastTag (d := d) (τ i.castSucc : ℝ) → ℝ) :
    {j : Fin n // j < i} → Axis d → ℝ := fun j a =>
      historyBrownAt (τ i.castSucc : ℝ) a (τ j.1.succ) (by
        have hj : j.1.succ ≤ i.castSucc := by
          exact Fin.succ_le_castSucc_iff.mpr j.2
        exact_mod_cast hτ hj) H -
      historyBrownAt (τ i.castSucc : ℝ) a (τ j.1.castSucc) (by
        have hj : j.1.castSucc ≤ i.castSucc := by
          exact Fin.castSucc_le_castSucc_iff.mpr (le_of_lt j.2)
        exact_mod_cast hτ hj) H

theorem pastStepsFromHistory_meas {n : ℕ} (τ : Fin (n+1) → ℝ≥0) (hτ : Monotone τ)
    (i : Fin n) : Measurable (fun H : PastTag (d := d) (τ i.castSucc : ℝ) → ℝ =>
      pastStepsFromHistory τ hτ i H) := by
  apply measurable_pi_iff.mpr
  intro j
  apply measurable_pi_iff.mpr
  intro a
  dsimp [pastStepsFromHistory]
  exact (historyBrownAt_meas (d := d) _ a _ _).sub
    (historyBrownAt_meas (d := d) _ a _ _)


theorem pastStepsFromHistory_eq {n : ℕ} (τ : Fin (n+1) → ℝ≥0) (hτ : Monotone τ)
    (i : Fin n) (w : Records d) :
    pastStepsFromHistory τ hτ i (E.history (τ i.castSucc : ℝ) w) =
      fun j => E.vectorStep (τ j.1.castSucc : ℝ) (τ j.1.succ : ℝ) w := by
  funext j
  funext a
  simp [pastStepsFromHistory, vectorStep, historyBrownAt_eq]

theorem brownVector_hasIndepIncrements_of_history
    (hstep : ∀ s t, 0 ≤ s → s ≤ t →
      IndepFun (E.vectorStep s t) (E.history s) E.P) :
    HasIndepIncrements E.brownVector E.P := by
  intro n τ hτ
  let X : Fin n → Records d → Axis d → ℝ :=
    fun i w => E.vectorStep (τ i.castSucc : ℝ) (τ i.succ : ℝ) w
  have hprefix : ∀ i : Fin n,
      IndepFun (X i) (fun w (j : {j : Fin n // j < i}) => X j.1 w) E.P := by
    intro i
    have hs : 0 ≤ (τ i.castSucc : ℝ) := by positivity
    have hst : (τ i.castSucc : ℝ) ≤ (τ i.succ : ℝ) := by
      exact_mod_cast hτ i.castSucc_le_succ
    have hInd := hstep _ _ hs hst
    have hEq : (fun w => pastStepsFromHistory τ hτ i (E.history (τ i.castSucc : ℝ) w)) =
        fun w j => X j.1 w := by
      funext w
      exact E.pastStepsFromHistory_eq τ hτ i w
    have hpm : Measurable (fun H : PastTag (d := d) (τ i.castSucc : ℝ) → ℝ =>
        pastStepsFromHistory τ hτ i H) := pastStepsFromHistory_meas τ hτ i
    have h := hInd.comp (measurable_id : Measurable
      (fun x : Axis d → ℝ => x)) hpm
    exact h.congr
      (Filter.Eventually.of_forall fun w => by rfl)
      (Filter.Eventually.of_forall fun w => congrFun hEq w)
  have hsteps := iIndepFun_of_prefix_indep X hprefix
  convert hsteps using 1
  ext i w a
  simp [X, brownVector, vectorStep]

theorem brownVector_hasIndepIncrements : HasIndepIncrements E.brownVector E.P :=
  E.brownVector_hasIndepIncrements_of_history
    (fun _ _ hs hst => E.vectorStep_indep_history hs hst)

theorem brownVector_gaussianProcess_of_history
    (hstep : ∀ s t, 0 ≤ s → s ≤ t →
      IndepFun (E.vectorStep s t) (E.history s) E.P) : IsGaussianProcess E.brownVector E.P :=
  HasIndepIncrements.isGaussianProcess (fun t => E.brownVector_gaussian t)
    (by
      filter_upwards [E.brown_zero] with w hw
      funext a
      simpa [brownVector] using hw a)
    (E.brownVector_hasIndepIncrements_of_history hstep)

theorem brownVector_gaussianProcess : IsGaussianProcess E.brownVector E.P :=
  HasIndepIncrements.isGaussianProcess (fun t => E.brownVector_gaussian t)
    (by
      filter_upwards [E.brown_zero] with w hw
      funext a
      simpa [brownVector] using hw a)
    E.brownVector_hasIndepIncrements

theorem brown_joint_gaussian_of_history
    (hstep : ∀ s t, 0 ≤ s → s ≤ t →
      IndepFun (E.vectorStep s t) (E.history s) E.P) :
    IsGaussianProcess (fun p : Sigma (fun _ : Axis d => ℝ≥0) =>
      fun w => E.brown p.1 (p.2 : ℝ) w) E.P := by
  apply (E.brownVector_gaussianProcess_of_history hstep).of_isGaussianProcess
  intro p
  refine ⟨{p.2}, ?_, ?_⟩
  · exact
      { toFun := fun x => x ⟨p.2, by simp⟩ p.1
        map_add' := by intros; simp
        map_smul' := by intros; simp
        cont := by fun_prop }
  · intro w
    rfl

theorem brown_joint_gaussian :
    IsGaussianProcess (fun p : Sigma (fun _ : Axis d => ℝ≥0) =>
      fun w => E.brown p.1 (p.2 : ℝ) w) E.P := by
  apply E.brownVector_gaussianProcess.of_isGaussianProcess
  intro p
  refine ⟨{p.2}, ?_, ?_⟩
  · exact
      { toFun := fun x => x ⟨p.2, by simp⟩ p.1
        map_add' := by intros; simp
        map_smul' := by intros; simp
        cont := by fun_prop }
  · intro w
    rfl

theorem vectorStep_coord_gaussian (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t)
    (a : Axis d) : HasGaussianLaw (fun w => E.vectorStep s t w a) E.P := by
  have hlaw : HasLaw (fun w => E.vectorStep s t w a)
      (gaussianReal 0 (t-s).toNNReal) E.P :=
    ⟨((measurable_pi_apply a).comp (E.vectorStep_measurable s t)).aemeasurable,
      E.vectorStep_coord_law s t hs hst a⟩
  exact hlaw.hasGaussianLaw

theorem brown_coord_gaussian (a : Axis d) (t : ℝ≥0) :
    HasGaussianLaw (fun w => E.brown a (t : ℝ) w) E.P := by
  have hEq : (fun w => E.vectorStep 0 (t : ℝ) w a) =ᵐ[E.P]
      (fun w => E.brown a (t : ℝ) w) := by
    filter_upwards [E.brown_zero] with w hw
    simp [vectorStep, hw a]
  exact (E.vectorStep_coord_gaussian 0 (t : ℝ) (by norm_num) (by positivity) a).congr hEq

theorem brown_coords_indep (t : ℝ≥0) :
    iIndepFun (fun a w => E.brown a (t : ℝ) w) E.P := by
  have h0 := E.vectorStep_coords_indep 0 (t : ℝ) (by norm_num) (by positivity)
  apply h0.congr
  intro a
  filter_upwards [E.brown_zero] with w hw
  simp [vectorStep, hw a]

theorem brown_covariance_zero_of_le (a b : Axis d) (hab : a ≠ b) (s t : ℝ≥0)
    (hst : s ≤ t) :
    cov[(fun w => E.brown a (s : ℝ) w), (fun w => E.brown b (t : ℝ) w); E.P] = 0 := by
  have hSameIndep := (E.brown_coords_indep s).indepFun hab
  have hSameA := (E.brown_coord_gaussian a s).memLp_two
  have hSameB := (E.brown_coord_gaussian b s).memLp_two
  have hSame : cov[(fun w => E.brown a (s : ℝ) w),
      (fun w => E.brown b (s : ℝ) w); E.P] = 0 :=
    hSameIndep.covariance_eq_zero hSameA hSameB
  have hInc := E.vectorStep_indep_history s.2 (show (s : ℝ) ≤ t from hst)
  let histA : (PastTag (d := d) (s : ℝ) → ℝ) → ℝ :=
    fun H => historyBrownAt (s : ℝ) a s le_rfl H
  have hIncIndep :
      (fun w => E.brown a (s : ℝ) w) ⟂ᵢ[E.P]
        (fun w => E.vectorStep (s : ℝ) (t : ℝ) w b) := by
    have hh := hInc.comp (measurable_pi_apply b) (historyBrownAt_meas _ a s le_rfl)
    have heq : (fun w => histA (E.history (s : ℝ) w)) =
        fun w => E.brown a (s : ℝ) w := by
      funext w
      exact E.historyBrownAt_eq _ a s le_rfl w
    exact hh.congr (Filter.Eventually.of_forall fun w => by rfl)
      (Filter.Eventually.of_forall fun w => congrFun heq w) |>.symm
  have hIncMem := (E.vectorStep_coord_gaussian (s : ℝ) (t : ℝ) s.2
      (show (s : ℝ) ≤ t from hst) b).memLp_two
  have hCovInc : cov[(fun w => E.brown a (s : ℝ) w),
      (fun w => E.vectorStep (s : ℝ) (t : ℝ) w b); E.P] = 0 :=
    hIncIndep.covariance_eq_zero hSameA hIncMem
  have hsplit : (fun w => E.brown b (t : ℝ) w) =
      (fun w => E.brown b (s : ℝ) w) + (fun w => E.vectorStep (s : ℝ) (t : ℝ) w b) := by
    funext w
    simp [vectorStep]
  rw [hsplit, covariance_add_right hSameA hSameB hIncMem, hSame, hCovInc]
  ring

theorem brown_covariance_zero (a b : Axis d) (hab : a ≠ b) (s t : ℝ≥0) :
    cov[(fun w => E.brown a (s : ℝ) w), (fun w => E.brown b (t : ℝ) w); E.P] = 0 := by
  rcases le_total s t with hst | hts
  · exact E.brown_covariance_zero_of_le a b hab s t hst
  · rw [covariance_comm]
    exact E.brown_covariance_zero_of_le b a hab.symm t s hts

theorem brown_axes_independent :
    iIndepFun (fun a w (t : ℝ≥0) => E.brown a (t : ℝ) w) E.P := by
  exact IsGaussianProcess.iIndepFun_of_covariance_eq_zero
    (T := Axis d) (S := fun _ : Axis d => ℝ≥0)
    E.brown_joint_gaussian
    (fun a t => (E.brown_meas a (t : ℝ)).aemeasurable)
    (fun a b hab s t => E.brown_covariance_zero a b hab s t)

end Experiment

end
end Landau.Velocity.Walk
