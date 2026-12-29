module
public import Sharp.Peak29FixedApprox
public import Sharp.ThinRelax28
public import Sharp.SplitHeat29RectangleWeak
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Peak

open Landau.Velocity.Atom

variable {m d : ℕ}

namespace Fixed
open Landau.Dynamics
variable {t a b c r δ : ℝ} {ν : Curve d} {x : Point m d}

open Landau.Sharp.Dual Landau.Sharp.Dual.SplitHeat
variable [NeZero d]

/-- At a boundary covariance the full energy coordinates are retained.
This includes vanishing weights with a nonzero moment defect. -/
theorem line_value (hd : 4 ≤ d) (hx : Valid x) {i : Fin d}
    (hi : Thin.delta x i = 0) (ht : t ∈ Ioc (0:ℝ) (1/5)) :
    value x t + scale t/25 ≤ (d:ℝ)+1 := by
  have hd' : 2 ≤ d := by omega
  have he : temp x i = (d:ℝ) :=
    (sub_eq_zero.mp ((div_eq_zero_iff.mp hi).resolve_right (order_pos hd').ne')).symm
  obtain ⟨E,_,_,_⟩ := universal_realization hd'
  obtain ⟨A,hA,hc,ha⟩ := approx hx
  have hh := convergence hd' E hA ha ht.1 (τ:=fun _ => t) tendsto_const_nhds
  apply le_of_tendsto (hh.add_const (scale t/25))
  filter_upwards with n
  obtain ⟨hv,hv₀⟩ := E.velocity_solution (hA n) hd'
  have hm : AxialData (E.pathLaw (A n).start 0) i := by
    rw [AxialData,hv₀,← code_temp]
    change cov (code (A n)) i i = _
    rw [hc]
    exact he
  exact Rectangle.axes_bound hd hv hm ht.1 (Rectangle.one_fifth ht.2)

#print axioms line_value

end Fixed
end Peak
end
end Landau.Sharp
