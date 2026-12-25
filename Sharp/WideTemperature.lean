module
public import Sharp.PhysicalProfile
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


/-- A dimension-independent fraction of the temperature range is covered
in all sufficiently large dimensions, without an input Fisher bound. -/
theorem high_band (hv : MomentFlow ν) (hd : 40 ≤ d) (ht : 0 < t)
    (hT : ∀ i, diagonal (ν 0) i ≤ 1 + order d/3) :
    ScaledD ν t ≤ (d:ℝ)+1 := by
  have hq := order_pos hv.dim
  have hp : (40:ℝ) ≤ d := by exact_mod_cast hd
  have hr : (d:ℝ)/order d ≤ 40/39 := by
    rw [div_le_iff₀ hq,order]
    linarith
  have hs := pow_le_pow_left₀ (show 0 ≤ (d:ℝ)/order d by positivity) hr 2
  apply physical_all_band hv ht (show (0:ℝ) < 2/3 by norm_num)
  · intro i
    rw [diffusivity,le_div_iff₀ hq]
    have hh := hT i
    unfold order at *
    linarith
  linarith

#print axioms high_band

end
end Landau.Sharp
