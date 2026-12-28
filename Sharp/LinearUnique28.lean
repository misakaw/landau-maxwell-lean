module
public import Sharp.LinearJoint28
public import Sharp.LinearKernel28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace CommonLinear

open Landau.Dynamics Landau.Velocity.Atom

variable {M : ℝ → Fin d → ℝ} {x : Space d} {f : Space d → ℝ} {C : ℝ}
    {ξ : Curve d}

/-- Uniqueness with a prescribed common coefficient. There is no
centering, diagonality, normalization of initial energy, or matching
between the covariance of the data and the coefficient in this result. -/
theorem unique (h : LinearLaw M ν) (k : LinearLaw M ξ)
    (hm : ∀ i, ContinuousOn (fun t => M t i) (Ici 0))
    (ha : ∀ t, 0 ≤ t → Allowed (M t))
    (h₀ : ν 0 = ξ 0) (ht : 0 ≤ t) : ν t = ξ t := by
  let _ := h.prob t ht
  let _ := k.prob t ht
  apply eq_of_mix_eq
  intro n
  have hrs := rescaling_reg n
  let N := fun u => smoothedCoeff (M u) (regR n) (regS n)
  have hc (i : Fin d) : ContinuousOn (fun u => N u i) (Ici 0) :=
    (continuousOn_const.mul (hm i)).add continuousOn_const
  have hh : flowDensity ν (regR n) (regS n) 0 = flowDensity ξ (regR n) (regS n) 0 :=
    by rw [flowDensity,flowDensity,h₀]
  exact (regularized h (regR n) hrs.2.1).unique (regularized k _ hrs.2.1) h.dim hc
    (fun u hu => allowed (ha u hu) hrs) (evolution h hm ha hrs.1 hrs.2.1)
    (evolution k hm ha hrs.1 hrs.2.1) hh ht

theorem prescribed_unique (hμ : Standard μ) (h : LinearLaw (prescribed μ) ν)
    (k : LinearLaw (prescribed μ) ξ) (h₀ : ν 0 = ξ 0) (ht : 0 ≤ t) : ν t = ξ t :=
  unique h k (fun i => (prescribed_cont μ i).continuousOn)
    (fun _ ht => hμ.prescribed_allowed h.dim ht) h₀ ht

#print axioms unique
#print axioms prescribed_unique

end CommonLinear

end
end Landau.Sharp
