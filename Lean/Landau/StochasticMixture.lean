module

public import Landau.AtAtom
public import Landau.AtomWeakLimit

@[expose] public section

/-! Obtain the mixture in the small-time entropy proof directly from
conditional scaling of the joint process, by evaluation at time one. -/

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

namespace Cloud

variable [NeZero d] {E : Experiment d} {A : Cloud ι d}

def JointScaling (E : Experiment d) (A : Cloud ι d) : Prop :=
  ∀ h, 0 < h → ∀ i, (atAtom E A i).map (scaledPair E A.start (A.z i) h) =
    E.P.map (joint (E.path (localModel A.start (A.z i) h)) E.brown)

theorem JointScaling.evaluate (he : JointScaling E A) (hh : 0 < h) (i : ι) :
    (atAtom E A i).map (centered E A i h) = localLaw A.start (A.z i) h := by
  let f := fun p : JointPath d => (p 1).1
  have hf : Measurable f := (measurable_pi_apply _).fst
  have h₁ := scaledPair_meas E A.start (A.z i) h
  have h₂ := joint_meas (E.path_meas (localModel A.start (A.z i) h)) E.brown_meas
  have hw := congrArg (Measure.map f) (he h hh i)
  rw [Measure.map_map hf h₁,Measure.map_map hf h₂] at hw
  rw [← local_law E]
  simpa only [f,Function.comp_def,scaledPair,scaleJoint,joint,NNReal.coe_mul,
    Real.coe_toNNReal _ hh.le,NNReal.coe_one,mul_one] using! hw

theorem JointScaling.component_law (he : JointScaling E A) (hh : 0 < h) (i : ι) :
    (atAtom E A i).map (E.velocity A.start h) = component A.start h (A.z i) := by
  rw [component,← he.evaluate hh i,
    Measure.map_map (fromAtom_smooth _ _ _).continuous.measurable (centered_meas E A i h)]
  exact congrArg (fun f => (atAtom E A i).map f)
    (funext fun _ => (from_to _ _ hh _).symm)

theorem atAtom_eq (E : Experiment d) (A : Cloud ι d) (i : ι) :
    atAtom E A i = E.P.map (fun w => (w,A.z i)) := by
  rw [atAtom,ProbabilityTheory.cond,startEvent_prob,Measure.restrict_congr_set
    (startEvent_eq E A i),start_restrict,smul_smul,ENNReal.inv_mul_cancel
      (ENNReal.ofReal_pos.mpr (A.positive i)).ne' ENNReal.ofReal_ne_top,one_smul]

theorem mixture_space (E : Experiment d) (A : Cloud ι d) :
    E.P.prod A.start = ∑ i, ENNReal.ofReal (A.p i) • atAtom E A i := by
  rw [start,combine,← Measure.sum_fintype,Measure.prod_sum_right,Measure.sum_fintype]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Measure.prod_smul_right,Measure.prod_dirac,atAtom_eq]

theorem JointScaling.mixture_law (he : JointScaling E A) (hh : 0 < h) :
    E.pathLaw A.start h = A.combined h := by
  have hm : Measurable (E.velocity A.start h) := E.flow_meas _ _
  rw [Experiment.pathLaw,mixture_space,← Measure.sum_fintype,Measure.map_sum hm.aemeasurable,
    Measure.sum_fintype,combined,combine]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Measure.map_smul _ hm.aemeasurable,he.component_law hh]

end Cloud


end
end Landau.Velocity.Atom
