module
public import Sharp.SplitHeat29TangentReference
public import Sharp.SplitHeat29TangentLabel
public import Sharp.SplitHeat29TangentData
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Tangent
open Turn Two Landau.Velocity.Walk BeamModel
variable {i j k : Fin d} {T δ : ℝ} {G : Profile} {p : Space d}

def drift1 (d : ℕ) (T s : ℝ) :=
  forceH d T s*(Hh d s-2*Bh d s) + order d*(forceC d T s*(Hc d s-2*Bc s))

theorem drift_eq (hd : 2 ≤ d) (hm : Standard μ) (k : Fin d) (T s : ℝ) :
    driftBill (prescribed μ s) (axis k (forceH d T s) (forceC d T s)) (clockTemp μ s) =
      drift0 d T s+diffusivity μ k*drift1 d T s := by
  rw [driftBill_alt]
  let F := fun z => forceC d T s*(g d s+Hc d s*z-2*(Bc s*z))
  change (∑ i, axis k (forceH d T s) (forceC d T s) i*
    changeRate (prescribed μ s) (clockTemp μ s) i) = _
  refine Eq.trans (b:=forceH d T s*(H d s+Hh d s*diffusivity μ k-
      2*(Line.base d s+Bh d s*diffusivity μ k))+order d*F (diffusivity μ k)) ?_ ?_
  · refine combine_affine hd hm k F ?_ ?_ ?_ rfl
    · rw [axis,ite_eq_left rfl,change_rate hd hm,hot_H hd,hot_mean hd]
    · intro i hi
      rw [axis,ite_eq_right hi,change_rate hd hm,cold_H hd,cold_mean]
    · intro z;unfold F;ring
  unfold F drift0 drift1
  ring

theorem drift_charge (d : ℕ) (T δ s : ℝ) :
    2*Orbit.clock.u s*(δ*drift1 d T s)+δ*(2*s*forceH d T s)+
      2*(1/2)*(forceH d T s*(Jh d s*δ)+order d*(forceC d T s*(Jc d s*δ))) =
    δ*(2*(forceH d T s*Yh d s+order d*(forceC d T s*Yc d s))) := by
  unfold drift1 Yh Yc
  ring

#print axioms drift_eq
#print axioms drift_charge

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
