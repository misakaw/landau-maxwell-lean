module
public import Sharp.AlignCompare28
public import Sharp.ShiftIso28Compare
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Align

open Landau.Dynamics Landau.Velocity.Atom

variable {P : Space d ≃L[ℝ] Space d} {j : Fin d} {x y w : Space d} {c z u v : ℝ}

theorem comparison [NeZero d] (hd : 2 ≤ d) : Comparison d := by
  intro μ t δ x y hs hm ht E X Y hX hY J hv hj
  have hx := CommonLinear.heat hd hs hm x zero_lt_one ht
  have hy := CommonLinear.heat hd hs hm y zero_lt_one ht
  have hl (z) := tagResidualSystem_linear_solution hs hd hm.1 hm.2.2 z
  have : IsProbabilityMeasure (tagResidualCurve μ δ x t) := (hl x).prob t ht.le
  have : IsProbabilityMeasure (tagResidualCurve μ δ y t) := (hl y).prob t ht.le
  rw [hx] at hX
  rw [hy] at hY
  change Moving.H (tagLaw μ y 1 t) - Moving.H (tagLaw μ x 1 t) ≤ _
  rw [hx,hy]
  refine (Shift.isometric_smoothed_entropy_compare (μ := tagResidualCurve μ δ x t)
    (ν := tagResidualCurve μ δ y t) hd
    (bandClock_pos_of_pos hd hm.1 hm.2.1 ht)
    ((hl x).second t ht.le) ((hl y).second t ht.le) hv hj X Y hX hY).trans_eq ?_
  unfold price
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

#print axioms comparison

end Align

end
end Landau.Sharp
