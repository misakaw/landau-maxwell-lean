module

public import Landau.ProcessScaling
public import Mathlib.Probability.ConditionalProbability

@[expose] public section

/-! Conditioning uses the actual event {V(0) = zᵢ}. Its probability
is pᵢ > 0. Conditional laws below are normalized probability laws. -/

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

def startEvent (E : Experiment d) (A : Cloud ι d) (i : ι) : Set (World d) :=
  {p | E.velocity A.start 0 p = A.z i}

def atAtom (E : Experiment d) (A : Cloud ι d) (i : ι) : Measure (World d) :=
  ProbabilityTheory.cond (E.P.prod A.start) (startEvent E A i)

theorem startEvent_eq (E : Experiment d) (A : Cloud ι d) (i : ι) :
    startEvent E A i =ᵐ[E.P.prod A.start] {p : World d | p.2 = A.z i} := by
  filter_upwards [E.flow_zero (physical_affine A.start) A.start] with p hp
  simp only [startEvent,Experiment.velocity,mem_ofPred_eq,hp]

theorem startEvent_prob (E : Experiment d) (A : Cloud ι d) (i : ι) :
    (E.P.prod A.start) (startEvent E A i) = ENNReal.ofReal (A.p i) := by
  rw [measure_congr (startEvent_eq E A i)]
  change (E.P.prod A.start) (Prod.snd ⁻¹' {A.z i}) = _
  rw [← Measure.map_apply measurable_snd (measurableSet_singleton _),E.prob_start,A.point_mass]

instance atAtom_prob (E : Experiment d) (A : Cloud ι d) (i : ι) :
    IsProbabilityMeasure (atAtom E A i) := by
  apply cond_isProbabilityMeasure
  rw [startEvent_prob]
  exact (ENNReal.ofReal_pos.mpr (A.positive i)).ne'

theorem conditional_map {Y : Type} [MeasurableSpace Y]
    (E : Experiment d) (A : Cloud ι d) (i : ι) {f : World d → Y} (hm : Measurable f)
    {ν : Measure Y} (he : ((E.P.prod A.start).restrict {p : World d | p.2 = A.z i}).map f =
      ENNReal.ofReal (A.p i) • ν) : (atAtom E A i).map f = ν := by
  rw [atAtom,ProbabilityTheory.cond,startEvent_prob,
    Measure.restrict_congr_set (startEvent_eq E A i),Measure.map_smul _ hm.aemeasurable,
    he,smul_smul,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (A.positive i)).ne'
      ENNReal.ofReal_ne_top,one_smul]

theorem scaled_path_law (hc : E.ContinuousPaths)
    (hb : StandardDrivers E.P E.information E.brown) (hi : HasIsometry E)
    (hs : Standard A.start) (hd : 2 ≤ d) (hh : 0 < h) (i : ι) :
    (atAtom E A i).map (scaledPair E A.start (A.z i) h) =
      E.P.map (joint (E.path (localModel A.start (A.z i) h)) E.brown) :=
  conditional_map E A i (scaledPair_meas _ _ _ _) (conditional_process hc hb hi hs hd hh i)

def centered (E : Experiment d) (A : Cloud ι d) (i : ι) (h : ℝ) (p : World d) :=
  toAtom A.start (A.z i) h (E.velocity A.start h p)

theorem centered_meas (E : Experiment d) (A : Cloud ι d) (i : ι) (h : ℝ) :
    Measurable (centered E A i h) :=
  (toAtom_cont _ _ _).measurable.comp (E.flow_meas _ _)

theorem centered_law (E : Experiment d) (hs : Standard A.start)
    (hd : 2 ≤ d) (hh : 0 < h) (i : ι) :
    (atAtom E A i).map (centered E A i h) = localLaw A.start (A.z i) h :=
  conditional_map E A i (centered_meas _ _ _ _) (conditional_law E hs hd hh i)

end Cloud


end
end Landau.Velocity.Atom
