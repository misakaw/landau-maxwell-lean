module
public import Sharp.Sway29Move
public import Sharp.Sway29Raw
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Sway
open Flex AngleMix
variable {d : ℕ}
variable {n : ℕ} {w : Fin n → ℝ}


variable {C P : ℝ → Fin n → (Mat d)} {Y V H D : ℝ → Fin n → Space d}
variable {M : Space d} {r u : ℝ}

theorem differential : Differential (d := d) := differential_of_rest (@Flex.raw_differential d)

/-- All six input paths are in the original coordinates. The right-hand
side uses their velocities relative to the moving diagonal frame. -/
theorem action_derivative (h : ∀ᶠ r in 𝓝 u, FrameAt w M C P Y V H D r) :
    HasDerivAt (fun z => action w (C z) (Y z) (H z))
      (action w (C u) (Y u) (D u) + feedback w (C u) (Y u) (H u) (V u) (P u)) u :=
  differential (d := d) h

#print axioms differential
#print axioms action_derivative

end Sway
end
end Landau.Sharp
