module

public import Landau.PhysicalTime
public import Landau.SmoothDatum

@[expose] public section

/-! Formula (28) follows from the fixed-time comparison, regularization
of the two opposite beams, and the atomic asymptotics. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {d : ℕ} {μ : Measure (Space d)} {ν ξ : Curve d} {t : ℝ}


open Atom

theorem supremum_bounds_of_static (hd : 2 ≤ d) (hS : StaticEstimate d) : SupremumBounds d := by
  let i : Fin d := ⟨0,by omega⟩
  obtain ⟨ν,h,he⟩ := (Beams.standard i).existence hd
  have hl := h.toNormalizedWeak.toWeak.atomic hS (Beams.normalized i) he
  exact beams_bound hS hd i h hl (fun n => h.smoothDatum (rescaling_reg n))

theorem supremum_bounds_high (hd : 3 ≤ d) : SupremumBounds d :=
  supremum_bounds_of_static (by omega) (high_static_estimate hd)


end
end Landau.Velocity
