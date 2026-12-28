module
public import Sharp.TangentEnd28
public import Sharp.TangentKernelLimit28
public import Sharp.TangentOrder28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Tangent

open ProbabilityTheory Landau.Velocity.Atom
open scoped NNReal

variable {q : ℕ} {j : Fin (q+1)} {v x : Space (q+1)} {c θ : ℝ}


variable (E : Experiment (q+1))

theorem terminal_normalized (he : E.ContinuousPaths) (hq : 0 < q) (hc : 0 ≤ c)
    (j : Fin (q+1)) (v : Space (q+1))
    (hQ : TendstoInMeasure E.P (error E j (v j)) atTop (fun _ => (0:ℝ))) :
    (Moving.tangent j c v).map (normalize j v 1) =
      pathLaw E.P (traceB E j (v j)) (floorVar q c) (offset j v) := by
  obtain ⟨u,hu,hl⟩ := end_limit E he hq hc j v hQ
  rw [← terminal_law E,Measure.map_map (normalize_cont _ _ _).measurable
    (E.path_meas _ _)]
  exact kernel_limit hq hc (offset j v)
    (transverse_meas E j (v j)) (auxiliary_meas E j (v j))
    (joint_indep E (independent E he _ _)) (traceB_standard E he hq j (v j))
    (fun i => signal_standard E hq he j (v j) (.inr i))
    (auxiliary_indep E (independent E he _ _))
    ((normalize_cont _ _ _).measurable.comp (E.path_meas _ _)) hu hl

theorem identified_of_variation (he : E.ContinuousPaths) (hq : 0 < q)
    (hQ : ∀ (j : Fin (q+1)) (a : ℝ),
      TendstoInMeasure E.P (error E j a) atTop (fun _ => (0:ℝ))) :
    Identified E.P (traceB E 0 0) := by
  intro j c hc v
  rw [terminal_normalized E he hq hc.le j v (hQ j _)]
  exact same_pathLaw (traceB_standard E he hq j (v j)) (traceB_indep E he j (v j))
    (traceB_standard E he hq 0 0) (traceB_indep E he 0 0)
    (floorVar_pos hq hc.le).ne' _

#print axioms identified_of_variation

end Tangent

end
end Landau.Sharp
