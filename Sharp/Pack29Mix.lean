module
public import Sharp.Pack29Box
@[expose] public section
namespace Landau.Sharp.Digits.Vector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace Axial
open Set

def quad (c m k r b v w x : ℝ) :=
  (m+k*x)*(r+b*x)-c*(v+w*x)^2

theorem mix (c m k r b v w x h : ℝ) :
    h*m*(m+k*h)*quad c m k r b v w x =
      (m+k*x)*((h-x)*(m+k*h)*quad c m k r b v w 0+
        x*m*quad c m k r b v w h) + c*x*(h-x)*h*(k*v-m*w)^2 := by
  unfold quad
  ring

theorem between {c m k r b v w x h : ℝ}
    (hc : 0 ≤ c) (hm : 0 < m) (hk : 0 ≤ k) (hx : x ∈ Icc 0 h)
    (ha : 0 ≤ quad c m k r b v w 0) (hb : 0 ≤ quad c m k r b v w h) :
    0 ≤ quad c m k r b v w x := by
  rcases hx.1.eq_or_lt with he|he
  · rwa [← he]
  have hp := he.trans_le hx.2
  have hs := sub_nonneg.mpr hx.2
  apply nonneg_of_mul_nonneg_right _ (show 0 < h*m*(m+k*h) by positivity)
  rw [mix]
  positivity

#print axioms between
end Axial

end
end Landau.Sharp.Digits.Vector
