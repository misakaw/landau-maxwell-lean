module

public import Landau.PicardLimit

@[expose] public section

/-! Joint uniqueness of the path and driving noise in law on the
common space. With equal noises we also have indistinguishability. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


open scoped NNReal
open TopologicalSpace

variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
  {μ : Measure (Space d)} {z : Space d}

abbrev JointPath (d : ℕ) := ℝ≥0 → Space d × (Axis d → ℝ)

def joint (V : ℝ → Ω → Space d) (B : Axis d → ℝ → Ω → ℝ) (w : Ω) : JointPath d :=
  fun t => (V t w,fun i => B i t w)

theorem joint_meas {V : ℝ → Ω → Space d} {B : Axis d → ℝ → Ω → ℝ}
    (hv : ∀ t, Measurable (V t)) (hb : ∀ i t, Measurable (B i t)) :
    Measurable (joint V B) :=
  Measurable.of_eval fun _ => (hv _).prodMk (Measurable.of_eval fun _ => hb _ _)

theorem indistinguishable {U V : ℝ → Ω → Space d}
    (hu : ∀ w, ContinuousOn (fun t => U t w) (Ici 0))
    (hv : ∀ w, ContinuousOn (fun t => V t w) (Ici 0))
    (he : ∀ t, 0 ≤ t → U t =ᵐ[P] V t) :
    ∀ᵐ w ∂P, ∀ t, 0 ≤ t → U t w = V t w := by
  have hh : ∀ᵐ w ∂P, ∀ n, U (denseSeq ℝ≥0 n) w = V (denseSeq ℝ≥0 n) w :=
    ae_all_iff.mpr fun n => he _ (denseSeq ℝ≥0 n).coe_nonneg
  filter_upwards [hh] with w hw t ht
  have h := (denseRange_denseSeq ℝ≥0).equalizer
    ((hu w).comp_continuous NNReal.continuous_coe (fun x => x.coe_nonneg))
    ((hv w).comp_continuous NNReal.continuous_coe (fun x => x.coe_nonneg))
    (funext hw)
  exact congrFun h ⟨t,ht⟩

namespace Motion
variable [IsProbabilityMeasure P] (X Y : Motion P μ z)

omit [IsProbabilityMeasure P] in
theorem joint_measurable : Measurable (joint X.path X.noise) :=
  joint_meas X.eqn.measurable (fun i _ => (X.standard.adapted i).measurable)

def replay (u : ℝ≥0 → Rule d) (L : NoisePaths d) : JointPath d :=
  fun t => (u t L,fun i => L i t)

theorem via_records {u : ℝ≥0 → Rule d} (hu : ∀ t, Measurable (u t))
    (he : ∀ t : ℝ≥0, X.path t =ᵐ[P] u t ∘ traceNoise X.noise) :
    P.map (joint X.path X.noise) = (P.map (traceNoise X.noise)).map (replay u) := by
  have hm : Measurable (replay u) := Measurable.of_eval fun t =>
    (hu t).prodMk (Measurable.of_eval fun i =>
      (measurable_pi_apply t).comp (measurable_pi_apply i))
  rw [Measure.map_map hm X.standard.trace_meas]
  apply map_eq_of_forall_ae_eq
    (X := fun t w => joint X.path X.noise w t)
    (Y := fun t w => replay u (traceNoise X.noise w) t)
    X.joint_measurable.aemeasurable (hm.comp X.standard.trace_meas).aemeasurable
  intro t
  filter_upwards [he t] with w hw
  exact Prod.ext hw rfl

variable [NeZero d]

theorem joint_law (hx : StepIsometry P X.info X.noise) (hy : StepIsometry P Y.info Y.noise) :
    P.map (joint X.path X.noise) = P.map (joint Y.path Y.noise) := by
  choose u hm hu hv using fun t : ℝ≥0 => X.common_rule Y hx hy t.coe_nonneg
  rw [X.via_records hm hu,Y.via_records hm hv,X.standard.trace_law Y.standard]

theorem unique (hx : StepIsometry P X.info X.noise) (hy : StepIsometry P Y.info Y.noise)
    (h : X.noise = Y.noise) : ∀ᵐ w ∂P, ∀ t, 0 ≤ t → X.path t w = Y.path t w := by
  refine indistinguishable X.eqn.paths Y.eqn.paths (fun t ht => ?_)
  obtain ⟨u,_,hu,hv⟩ := X.common_rule Y hx hy ht
  rw [h] at hu
  exact hu.trans hv.symm

end Motion

end
end Landau.Velocity.Walk
