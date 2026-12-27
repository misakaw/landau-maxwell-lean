module
public import Sharp.ClockCentered
public import Landau.StochasticMixture
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


open Landau.Velocity.Atom

variable {ι : Type*} [Fintype ι] [NeZero d] {E : Experiment d}
  {A : Cloud ι d} {V : World d → Space d}

/-- Fixed mesh family for a single atom. The positive time is a free
argument, while the mesh parameter in the definition stays equal to 1. -/
def tagFlow (A : Cloud ι d) (k : ι) := tagLaw A.start (A.z k) 1

theorem clock_conditional (E : Experiment d) (hd : 2 ≤ d) (hs : Standard A.start)
    (ht : 0 < t) (k : ι) :
    MeasurePreserving (clockPosition E A.start t) (A.atAtom E k) (tagFlow A k t) := by
  have hp : A.atAtom E k = E.P.prod (Measure.dirac (A.z k)) := by
    rw [Cloud.atAtom_eq,Measure.prod_dirac]
  let ρ := Measure.dirac (A.z k)
  have hj : (clockSystem A.start t).gridLaw ρ 1 1 = (Walk.physical A.start).gridLaw ρ t t := by
    funext n
    apply ProbabilityMeasure.toMeasure_injective
    change (clockSystem A.start t).law ρ (mesh 1 n) (grid (mesh 1 n) 1) =
      (Walk.physical A.start).law ρ (mesh t n) (grid (mesh t n) t)
    rw [grid_end zero_lt_one,grid_end ht,Walk.System.law,Walk.System.law,clock_step A.start ht.le]
    simp [mesh]
  refine ⟨clock_meas _ _ _,?_⟩
  rw [hp,clockPosition,E.flow_law _ (dirac_second (A.z k)) zero_le_one]
  have he := (Cloud.tagged_branches hs hd ht).tagged
    (Cloud.tagged_branches hs hd zero_lt_one) hs hd k ht.le
  change (clockSystem A.start t).curve ρ 1 1 = tagLaw A.start (A.z k) 1 t
  rw [← he]
  change (clockSystem A.start t).curve ρ 1 1 = (Walk.physical A.start).curve ρ t t
  rw [Walk.System.curve,Walk.System.curve,hj]

theorem clock_atAtom_prob (E : Experiment d) (A : Cloud ι d) (k : ι) :
    IsProbabilityMeasure (A.atAtom E k) := by
  rw [Cloud.atAtom_eq]
  refine ⟨?_⟩
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,Set.preimage_univ,measure_univ]

theorem clock_atAtom_bound (E : Experiment d) (A : Cloud ι d) (k : ι) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ A.atAtom E k ≤ c • E.P.prod A.start := by
  refine ⟨(ENNReal.ofReal (A.p k))⁻¹,
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (A.positive k)).ne',?_⟩
  rw [Cloud.atAtom,ProbabilityTheory.cond,Cloud.startEvent_prob]
  intro s
  rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_right (Measure.restrict_le_self s) _

theorem ClockDerivative.tagged (h : ClockDerivative E A.start t V)
    (hv : MomentFlow ν) (he : ν 0 = A.start) (ht : 0 < t) (k : ι) :
    LawTangent (A.atAtom E k) (tagFlow A k) t (clockPosition E A.start t) V := by
  have hs : Standard A.start := he ▸ hv.normal 0 le_rfl
  obtain ⟨c,hc,hP⟩ := clock_atAtom_bound E A k
  refine ⟨clock_conditional E hv.dim hs ht k,
    fun i => (h.1 i).of_measure_le_smul hc hP,clockQuot E A.start t,?_,?_⟩
  · filter_upwards [clock_event ht zero_lt_one] with u hu
    rw [clock_travel E A.start t hu.1]
    exact clock_conditional E hv.dim hs hu.2.1 k
  intro i
  have hu := (h.2 i).const_mul c.toReal
  rw [mul_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg (fun _ => sq_nonneg _))
    ?_ hu
  filter_upwards [clock_event ht zero_lt_one] with u hu'
  have hi := ((clockQuot_mem E hv he ht hu'.2.1 i).sub (h.1 i)).integrable_sq
  have hh := integral_mono_measure hP (ae_of_all _ fun _ => sq_nonneg _) (hi.smul_measure hc)
  rw [integral_smul_measure,smul_eq_mul] at hh
  exact hh

#print axioms clock_conditional
#print axioms ClockDerivative.tagged

end
end Landau.Sharp
