module
public import Sharp.Beam28Gate
public import Sharp.GradDense28DetectFinal
public import Sharp.MomentLaw28PolyLaw
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

open Landau.Velocity.Walk

/-- All three analytic hypotheses of the polynomial comparison follow
from the normalization of the initial data in principal axes. -/
theorem rich [NeZero d] (hd : 2 ≤ d) (hs : Standard μ) : Rich μ where
  law _ := tagLaw_polyLaw hd hs
  tail z t ht := by
    refine ⟨?_,fun a => MomentLaw28.linearExp_integrable hd hs ht.le⟩
    exact fun hf => hf.tagLaw_integrable hd hs ht.le
  detect z t ht := by
    have : IsProbabilityMeasure (tagLaw μ z 1 t) :=
      (CommonLinear.prescribed_law hd hs (dirac_second z) zero_lt_one).prob _ ht.le
    exact GradDense28DetectFinal.detect_of_probability _

namespace Three

theorem finite {ι : Type*} [Fintype ι] {A : Cloud ι 3} {k : Fin 3} {ν : Curve 3}
    (hv : MomentFlow ν) (he : ν 0 = A.start) (h : AxialData A.start k) (ht : 0 < t) :
    ScaledD ν t ≤ 4 :=
  finite_all hv he h (rich hv.dim (he ▸ hv.normal 0 le_rfl)) ht

#print axioms rich
#print axioms finite

end Three

end Dual

end
end Landau.Sharp
