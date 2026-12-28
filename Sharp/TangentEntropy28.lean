module
public import Sharp.TangentSpectral28
public import Sharp.MovingShear28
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


theorem shear_eq (j : Fin (q+1)) (v : Space (q+1)) (t : ℝ) :
    Moving.shear j (Real.sqrt (width q (v j))) (height q) (correction j v t) =
      normalize j v t := funext fun x => Moving.shear_apply _ _ _ _ x

theorem exact_entropy (E : Experiment (q+1)) (he : E.ContinuousPaths)
    (hq : 0 < q) (hc : 0 ≤ c) (j : Fin (q+1)) (v : Space (q+1)) :
    Moving.H (Moving.tangent j c v) +
      brownianPsi E.P (traceB E 0 0) (floorVar q c) (offset j v) =
      -Real.log ((Real.sqrt (width q (v j)))^q * height q) := by
  have hid := identified_nonnegative E he hq hc j v (error_limit E he hq j _)
  obtain ⟨ρ,hm,hp,hρ,hi⟩ := output_density hq hc (traceB_standard E he hq 0 0)
    (traceB_indep E he 0 0) (offset j v)
  rw [← shear_eq] at hid
  rw [brownianPsi,← hid]
  exact Moving.shear_entropy_identity (Real.sqrt_pos.mpr (width_pos hq _)) (height_pos hq)
    (correction_cont _ _ _).measurable hm (fun y => (hp y).le) (hid.trans hρ) hi

theorem formula (E : Experiment (q+1)) (he : E.ContinuousPaths) (hq : 0 < q) :
    EntropyFormula E.P (traceB E 0 0) :=
  fun j _ hc v => exact_entropy E he hq hc.le j v

theorem tangent_order (hd : 2 ≤ d) [NeZero d] : Moving.TangentOrder d := by
  cases d with
  | zero => omega
  | succ q =>
    have hq : 0 < q := by omega
    obtain ⟨E,he,_,_⟩ := universal_realization hd
    exact order_of_formula hq (traceB_standard E he hq 0 0) (traceB_indep E he 0 0)
      (formula E he hq)

#print axioms exact_entropy
#print axioms tangent_order

end Tangent

end
end Landau.Sharp
