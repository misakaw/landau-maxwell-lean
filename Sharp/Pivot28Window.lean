module
public import Sharp.Pivot28Finish
public import Sharp.Boost28Result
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

namespace Prompt.Pivot
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ κ : ℝ}

open Landau.Velocity.Walk

theorem range_of_inside (ht : 0 < t) (hs : Boost.inside t δ) :
    Range (Axial.timeX t) (δ/Axial.timeX t) := by
  have hx := Axial.timeX_pos ht
  have hd : 0 < δ := lt_trans (by positivity) hs.2.1
  refine ⟨hx,hs.1.le,(div_pos hd hx).le,(div_le_iff₀ hx).mpr ?_⟩
  apply hs.2.2.le.trans_eq
  unfold Boost.boundary
  ring

theorem Range.result (h : Range x r) (he : δ = x*r) :
    amount x δ (shift x r) (topH x δ (shift x r))
        (topC x δ (shift x r)) (win x r) (cold x r)+2*shift x r*limit x r ≤
      2*((order 3+2)*x*(y x)^2/unit x) := by
  rw [he]
  exact h.finish

theorem Range.weights (h : Range x r) (he : δ = x*r) (k i : Fin 3) :
    0 ≤ 1/Prompt.weights k (win x r) (cold x r) i-2*heat x δ+(0 : Space 3) i := by
  rw [he]
  exact h.coefficient k i

/-- The exact scalar threshold for this sufficient test. -/
def threshold (t δ : ℝ) := limit (Axial.timeX t) (δ/Axial.timeX t)

#print axioms range_of_inside

end Prompt.Pivot

end Dual

end
end Landau.Sharp
