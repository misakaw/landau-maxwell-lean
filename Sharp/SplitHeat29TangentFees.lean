module
public import Sharp.SplitHeat29TangentReference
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

theorem fee_mean (hd : 2 ≤ d) (hm : Standard μ) (k : Fin d)
    (r l s c v : ℝ) :
    fee k (axis k r l) c v (chordInfo μ 0 ((d:ℝ)/order d) s) =
      2*r*(2*v*c+4*v^2*(infoCold d s+diffusivity μ k*infoSlope d s)) := by
  let F := fun z => r*(2*v*c+4*v^2*(infoCold d s+z*infoSlope d s))
  simp only [fee,axis,ite_true,info_affine hd]
  change (2/order d)*(∑ i ∈ Finset.univ.erase k, F (Velocity.diagonal μ i)) = _
  rw [affine_sum hd hm k F (by intro x; unfold F;ring)]
  have hq := order_pos hd
  unfold F
  field_simp

def fee1 (d : ℕ) (T δ s : ℝ) :=
  hotP d T s*(4*s*Orbit.clock.c s+8*feeRate d T δ s)

theorem fee_eq (hd : 2 ≤ d) (hm : Standard μ) (k : Fin d) (T s : ℝ) :
    fee k (axis k (hotP d T s) (coldP d T s)) (Orbit.clock.c s)
      ((gauge T (diffusivity μ k)).diff s) (chordInfo μ 0 ((d:ℝ)/order d) s) =
    fee0 d T s+diffusivity μ k*fee1 d T (diffusivity μ k) s := by
  rw [fee_mean hd hm]
  have he : (gauge T (diffusivity μ k)).diff s =
      (trialHeat T).diff s+diffusivity μ k*s := by
    simp only [gauge,Profile.diff]
    ring
  rw [he,fee0,fee1,feeRate]
  ring

theorem charge_eq (hd : 2 ≤ d) (μ : Measure (Space d)) (k : Fin d) (T δ s : ℝ) :
    (gauge T δ).charge (scheme μ k T) k s = charge0 d T s+δ*(2*s*forceH d T s) := by
  have he : (scheme μ k T).q s = axis k (forceH d T s) (forceC d T s) :=
    scheme_force hd _ _ _ _
  rw [charge_pair he]
  simp only [gauge,charge0]
  ring

#print axioms fee_eq
#print axioms charge_eq

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
