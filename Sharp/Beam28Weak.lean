module
public import Sharp.Beam28Frame
public import Sharp.Beam28Rich
public import Sharp.Beam28Lift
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

namespace Three

/-- All positive times, with no restriction on the initial law along
the distinguished line except the moment-flow normalization. -/
theorem axial {ν : Curve 3} {k : Fin 3} (hv : MomentFlow ν) (h : AxialData (ν 0) k)
    (ht : 0 < t) : ScaledD ν t ≤ 4 := by
  obtain ⟨E,_,_,_⟩ := universal_realization hv.dim
  refine finiteCloudCap_lift E ht ?_ hv h
  intro ι _ A _ ha ξ hξ he
  exact finite hξ he ha ht

/-- Original coordinates. Transverse energy is zero exactly for a
unit direction containing the initial velocity almost surely. -/
theorem line {ν : Curve 3} {w : Space 3} (hv : Weak ν) (hn : Normalized (ν 0))
    (hw : r2 w = 1) (hz : Thin.transverse (ν 0) w = 0) (ht : 0 < t) :
    ScaledD ν t ≤ 4 := by
  obtain ⟨ξ,k,hm,ha,he⟩ := axial_of_line hv hn hw hz
  rw [← he t ht]
  exact axial hm ha ht

theorem supported {ν : Curve 3} {w : Space 3} (hv : Weak ν) (hn : Normalized (ν 0))
    (hw : r2 w = 1) (hz : ∀ᵐ v ∂ν 0, ∃ a : ℝ, v = a • w) (ht : 0 < t) :
    ScaledD ν t ≤ 4 := by
  apply line hv hn hw _ ht
  unfold Thin.transverse
  apply integral_eq_zero_of_ae
  filter_upwards [hz] with v h
  obtain ⟨a,rfl⟩ := h
  have he : vdot w (a • w) = a := by
    simpa only [one_smul,vdot_self,hw,one_mul,mul_one] using vdot_smul w w 1 a
  rw [he,← vdot_self,vdot_smul,vdot_self,hw,Pi.zero_apply]
  ring

#print axioms axial
#print axioms line
#print axioms supported

end Three

end Dual

end
end Landau.Sharp
