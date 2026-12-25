module
public import Sharp.SmallClocks
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} {ν : Curve d} {t a b : ℝ}

variable {δ A B : ℝ}


def PolynomialCost (ν : Curve d) (C b a : ℝ) : Prop :=
  ∀ x, 0 < x → ∀ n, Regular (flowLog ν (regR n) (regS n) x) →
    sliceCost ν n x ≤ C-2*b*scale x+3*a*scale x^2 + (C-b*scale x+a*scale x^2)^2/(d:ℝ)

theorem planar_cost {ν : Curve 2} (hv : MomentFlow ν) :
    PolynomialCost ν 2 (11/5) (4/5) := by
  intro x hx n hr
  obtain ⟨hs,hu⟩ := scale_range hx
  have hp : 0 < 1-scale x := sub_pos.mpr hu
  have hh := exact_cold_slice hv hx n hr (by positivity) (clocks_two x).1
  rw [(clocks_two x).2] at hh
  have hw := curve_bound_2 hs.le hu.le
  norm_num [order] at hh hw ⊢
  exact hh.trans hw

theorem spatial_cost {ν : Curve 3} (hv : MomentFlow ν) :
    PolynomialCost ν (58/25) (187/100) (2/5) := by
  intro x hx n hr
  obtain ⟨hs,hu⟩ := scale_range hx
  have hp : 0 < 1-scale x := sub_pos.mpr hu
  have hh := exact_cold_slice hv hx n hr (by positivity) (clocks_three x).1
  rw [(clocks_three x).2] at hh
  have hw := curve_bound_3 hs.le hu.le
  norm_num [order] at hh hw ⊢
  exact hh.trans hw

#print axioms planar_cost
#print axioms spatial_cost

end
end Landau.Sharp
