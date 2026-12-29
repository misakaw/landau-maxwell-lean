module
public import Sharp.Peak29FixedNear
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

theorem shift_band (hd : 4 ≤ d) (ha : 0 < a) :
    ∃ ε > (0:ℝ), ∀ t ∈ Icc a (1/5), ∀ ξ : Curve d, Weak ξ → Normalized (ξ 0) →
      ∀ w : Space d, r2 w = 1 → Thin.transverse (ξ 0) w ≤ ε →
        ScaledD ξ t + scale t/50 ≤ (d:ℝ)+1 := by
  let : NeZero d := ⟨by omega⟩
  have hd' : 2 ≤ d := by omega
  have hq := order_pos hd'
  have hh : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i, Safe d a r i :=
    eventually_all.mpr (neighborhood hd ha)
  have h0 : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,h⟩ := (h0.and hh).exists
  refine ⟨order d*r,mul_pos hq hr,?_⟩
  intro t ht ξ hv hn w hw he
  obtain ⟨η,i,hm,_,hj,hx⟩ := line_frame hv hn hw
  have hp := (mul_le_mul_iff_right₀ hq).mp (hj.trans he)
  rw [← hx t (ha.trans_le ht.1)]
  exact h i t ht η hm hp

#print axioms shift_band

end Fixed
end Peak
end
end Landau.Sharp
