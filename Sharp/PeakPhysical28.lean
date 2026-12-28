module
public import Sharp.PeakReference28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Peak

open Landau.Velocity.Atom Landau.Dynamics

variable {m : ℕ} {A : Cloud (Fin m) d}


variable [NeZero d] {x : Point m d}

theorem data_ref (hx : Valid x) (t : ℝ) :
    data x t = Moving.data 0 t (reference x) := by
  ext i
  simp only [data,Moving.data,diffusivity,ref_temp hx]

theorem branch_ref (hd : 2 ≤ d) (hx : Valid x) (ht : 0 < t) (k : Fin m) :
    branch x t k = tagLaw (reference x) (label x k) t t := by
  rw [branch,source,data_ref hx]
  have he := Moving.terminal_eq hd 0 ht (reference x) (Moving.label 0 t (label x k))
  rwa [Moving.start_label 0 ht] at he

/-- The clock law can use a source law distinct from the coefficient law. -/
theorem separate_clock (E : Experiment d) (μ ρ : Measure (Space d))
    [IsProbabilityMeasure ρ] (hρ : SecondMoments ρ) (ht : 0 < t) :
    (E.P.prod ρ).map (clockPosition E μ t) = (Walk.physical μ).curve ρ t t := by
  rw [clockPosition,E.flow_law _ hρ zero_le_one]
  have hj : (clockSystem μ t).gridLaw ρ 1 1 = (Walk.physical μ).gridLaw ρ t t := by
    funext n
    apply ProbabilityMeasure.toMeasure_injective
    change (clockSystem μ t).law ρ (mesh 1 n) (grid (mesh 1 n) 1) =
      (Walk.physical μ).law ρ (mesh t n) (grid (mesh t n) t)
    rw [grid_end zero_lt_one,grid_end ht,Walk.System.law,Walk.System.law,clock_step μ ht.le]
    simp [mesh]
  rw [Walk.System.curve,Walk.System.curve,hj]

theorem lawAt_clock (hd : 2 ≤ d) (E : Experiment d) (hx : Valid x) (ht : 0 < t) :
    lawAt x t = (E.P.prod (origin x)).map (clockPosition E (reference x) t) := by
  have hm := clock_meas E (reference x) t
  rw [origin,atomic,← Measure.sum_fintype,Measure.prod_sum_right,
    Measure.map_sum hm.aemeasurable,Measure.sum_fintype,lawAt]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Measure.prod_smul_right,Measure.map_smul _ hm.aemeasurable,
    separate_clock E _ _ (dirac_second _) ht,branch_ref hd hx ht k]
  rfl

/-- The limiting law is the physical propagator for the full prescribed
temperature applied to the visible initial measure. -/
theorem lawAt_physical (hd : 2 ≤ d) (hx : Valid x) (ht : 0 < t) :
    letI := origin_prob hx
    lawAt x t = (Walk.physical (reference x)).curve (origin x) t t := by
  let _ := origin_prob hx
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  rw [lawAt_clock hd E hx ht,separate_clock E _ _ (origin_second _) ht]

#print axioms lawAt_physical

end Peak

end
end Landau.Sharp
