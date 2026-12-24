module

public import Landau.PicardStep
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

/-! Both processes can be recovered at each fixed time by the same
measurable function of their respective driving paths. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
  {μ : Measure (Space d)} {z : Space d} {T a : ℝ}

theorem in_measure_of_square [IsFiniteMeasure P] {U : ℕ → Ω → Space d} {V : Ω → Space d}
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hu : ∀ n, SquareBound P (fun w => V w - U n w) (b n)) :
    TendstoInMeasure P U atTop V := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  have hz : Tendsto (fun n => b n / ε^2) atTop (𝓝 0) := by
    simpa using hb.div_const (ε^2)
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hz
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => r2_nonneg _)
    (hu n).square.int (ε^2)
  rw [le_div_iff₀ (by positivity : 0 < ε^2),mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg ε)).trans
    (h.trans (hu n).bound)
  intro w hw
  change ε ≤ dist (U n w) (V w) at hw
  rw [dist_comm,dist_eq_norm] at hw
  exact (pow_le_pow_left₀ hε.le hw 2).trans (norm_sq (V w - U n w))

namespace Motion

variable (X Y : Motion P μ z)
variable [IsProbabilityMeasure P]

theorem first_common (ht : 0 ≤ T) :
    ∃ a > 0, X.Common Y a T := by
  obtain ⟨A,hA,hx⟩ := X.bounded T ht
  obtain ⟨B,hB,hy⟩ := Y.bounded T ht
  refine ⟨A+B,by positivity,fun t hs => ?_⟩
  have hu : A+B ≤ (A+B) * Real.exp (rate d T*t) :=
    le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp_iff.mpr (mul_nonneg (rate_nonneg _ _) hs.1))
  refine ⟨fun _ => z,⟨measurable_const,measurable_const,?_,?_⟩,
    ⟨measurable_const,measurable_const,?_,?_⟩⟩
  · exact (X.square hs.1).sub (Square.const z)
  · exact (hx _ hs).trans ((le_add_of_nonneg_right hB.le).trans hu)
  · exact (Y.square hs.1).sub (Square.const z)
  exact (hy _ hs).trans ((le_add_of_nonneg_left hA.le).trans hu)

variable [NeZero d]

theorem all_common (hx : StepIsometry P X.info X.noise)
    (hy : StepIsometry P Y.info Y.noise) (ha : 0 < a) (h : X.Common Y a T) (n : ℕ) :
    X.Common Y (a * (1/2:ℝ)^n) T := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ,← mul_assoc,mul_one_div]
    exact X.halve Y hx hy (by positivity) ih

theorem common_rule (hx : StepIsometry P X.info X.noise)
    (hy : StepIsometry P Y.info Y.noise) (ht : 0 ≤ t) :
    ∃ u : Rule d, Measurable u ∧
      X.path t =ᵐ[P] u ∘ traceNoise X.noise ∧
      Y.path t =ᵐ[P] u ∘ traceNoise Y.noise := by
  obtain ⟨a,ha,h⟩ := X.first_common Y ht
  choose u hu hv using fun n =>
    X.all_common Y hx hy ha h n t (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩)
  have hm : Tendsto (fun n : ℕ => a * (1/2:ℝ)^n * Real.exp (rate d t*t)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)).const_mul a).mul_const (Real.exp (rate d t*t))
  have hs := in_measure_of_square (U := fun n => u n ∘ traceNoise X.noise)
    (V := X.path t) hm (fun n => (hu n).error)
  have hk := in_measure_of_square (U := fun n => u n ∘ traceNoise Y.noise)
    (V := Y.path t) hm (fun n => (hv n).error)
  obtain ⟨p,hp,h₁⟩ := hs.exists_seq_tendsto_ae
  obtain ⟨q,hq,h₂⟩ := (hk.comp hp.tendsto_atTop).exists_seq_tendsto_ae
  let f : Rule d := fun L i => limsup (fun n => u (p (q n)) L i) atTop
  refine ⟨f,Measurable.of_eval (fun i => Measurable.limsup
    fun n => (measurable_pi_apply i).comp (hu (p (q n))).measurable),?_,?_⟩
  · filter_upwards [h₁] with w hw
    exact funext fun i => (tendsto_pi_nhds.mp (hw.comp hq.tendsto_atTop) i).limsup_eq.symm
  · filter_upwards [h₂] with w hw
    exact funext fun i => (tendsto_pi_nhds.mp hw i).limsup_eq.symm

end Motion

end
end Landau.Velocity.Walk
