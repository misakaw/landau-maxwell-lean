module

public import Landau.JointDiffusion
public import Landau.RestoredMotion

@[expose] public section

/-! Joint scaling of the velocity and the Brownian motion as processes.
Time is indexed by ℝ≥0 with the product σ-algebra. All paths are continuous. -/

namespace Landau.Velocity.Atom
open MeasureTheory Set Filter Topology Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h t : ℝ}

variable {ι : Type*} [Fintype ι]


open ProbabilityTheory
open scoped NNReal

def scaleJoint (μ : Measure (Space d)) (z : Space d) (h : ℝ)
    (L : JointPath d) : JointPath d := fun t =>
  (toAtom μ z h (L (h.toNNReal*t)).1,
    fun i => (Real.sqrt h)⁻¹ * (L (h.toNNReal*t)).2 i)

theorem scaleJoint_meas (μ : Measure (Space d)) (z : Space d) (h : ℝ) :
    Measurable (scaleJoint μ z h) := by
  apply Measurable.of_eval
  intro t
  have hm := measurable_pi_apply (X := fun _ : ℝ≥0 => Space d × (Axis d → ℝ)) (h.toNNReal*t)
  exact ((toAtom_cont μ z h).measurable.comp hm.fst).prodMk (Measurable.of_eval fun i =>
    measurable_const.mul ((measurable_pi_apply i).comp hm.snd))

theorem scale_unscaled {Ω : Type} (μ : Measure (Space d)) (z : Space d) (hh : 0 < h)
    (V : ℝ → Ω → Space d) (B : Axis d → ℝ → Ω → ℝ) :
    scaleJoint μ z h ∘ joint (unscaled μ z h V) (accelerated B h⁻¹) = joint V B := by
  funext w t
  simp only [Function.comp_apply,scaleJoint,joint,unscaled,accelerated,NNReal.coe_mul,
    Real.coe_toNNReal _ hh.le,inv_mul_cancel_left₀ hh.ne',to_from μ z hh,Real.sqrt_inv,inv_inv,
    inv_mul_cancel_left₀ (Real.sqrt_pos_of_pos hh).ne']

variable [NeZero d] {E : Experiment d} {A : Cloud ι d}

def HasIsometry (E : Experiment d) : Prop :=
  ∀ (F : Filtration ℝ (inferInstance : MeasurableSpace (Records d)))
    (B : Axis d → ℝ → Records d → ℝ),
    StandardDrivers E.P F B → StepIsometry E.P F B

theorem Compatible.motion_scaling (hz : Compatible μ z) (hh : 0 < h)
    (hc : E.ContinuousPaths) (hb : StandardDrivers E.P E.information E.brown)
    (hi : HasIsometry E) :
    E.P.map (scaleJoint μ z h ∘ joint (E.path (physicalModel μ z)) E.brown) =
      E.P.map (joint (E.path (localModel μ z h)) E.brown) := by
  let X := Experiment.motion hc hb μ z
  let Y := hz.restored hh hc hb
  have hh' := X.joint_law Y (hi _ _ X.standard) (hi _ _ Y.standard)
  have hw := congrArg (Measure.map (scaleJoint μ z h)) hh'
  rw [Measure.map_map (scaleJoint_meas _ _ _) X.joint_measurable,
    Measure.map_map (scaleJoint_meas _ _ _) Y.joint_measurable] at hw
  exact hw.trans (congrArg (fun f => E.P.map f) (scale_unscaled μ z hh
    (E.path (localModel μ z h)) E.brown))

theorem motion_section (E : Experiment d) (hc : E.ContinuousPaths)
    (μ : Measure (Space d)) (z : Space d) :
    (fun w => joint (E.velocity μ) E.drivers (w,z)) =ᵐ[E.P]
      joint (E.path (physicalModel μ z)) E.brown := by
  have he := indistinguishable (P := E.P) (U := fun t w => E.velocity μ t (w,z))
    (V := E.path (physicalModel μ z))
    (fun w => E.flow_paths hc (physical_affine μ) (w,z)) (hc _)
    (fun t _ => E.flow_section (physical_affine μ) t z)
  filter_upwards [he] with w hw
  exact funext fun t => Prod.ext (hw _ t.coe_nonneg) rfl

def scaledPair (E : Experiment d) (μ : Measure (Space d)) (z : Space d) (h : ℝ) :
    World d → JointPath d :=
  scaleJoint μ z h ∘ joint (E.velocity μ) E.drivers

theorem scaledPair_meas (E : Experiment d) (μ : Measure (Space d)) (z : Space d) (h : ℝ) :
    Measurable (scaledPair E μ z h) :=
  (scaleJoint_meas _ _ _).comp (joint_meas (fun _ => (E.velocity_adapted μ).measurable)
    (fun i _ => (E.drivers_adapted i).measurable))

theorem Cloud.conditional_process (hc : E.ContinuousPaths)
    (hb : StandardDrivers E.P E.information E.brown) (hi : HasIsometry E)
    (hs : Standard A.start) (hd : 2 ≤ d) (hh : 0 < h) (i : ι) :
    ((E.P.prod A.start).restrict {p : World d | p.2 = A.z i}).map
        (scaledPair E A.start (A.z i) h) =
      ENNReal.ofReal (A.p i) • E.P.map
        (joint (E.path (localModel A.start (A.z i) h)) E.brown) := by
  have hm := scaledPair_meas E A.start (A.z i) h
  rw [start_restrict,Measure.map_smul _ hm.aemeasurable,Measure.map_map hm measurable_prodMk_right]
  have he := (compatible hs hd i).motion_scaling hh hc hb hi
  rw [← he]
  refine congrArg _ (Measure.map_congr ?_)
  filter_upwards [motion_section E hc A.start (A.z i)] with w hw
  exact congrArg (scaleJoint A.start (A.z i) h) hw


end
end Landau.Velocity.Atom
