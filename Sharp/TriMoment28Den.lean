module
public import Sharp.TriMoment28Limit
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

namespace Estimates

def width (q : ℝ) := 1-q^4
def lower (q : ℝ) := width q - (q^4-q^12)/2
def upper (q : ℝ) := width q + (q^4-q^12)/4
def velocity (q : ℝ) := 4*q^4*(1-q)
def scaleFactor (q : ℝ) := 8*width q*velocity q

theorem lower_eq (q : ℝ) : lower q = (width q)^2*(1+q^4/2) := by
  unfold lower width
  ring

theorem upper_eq (q : ℝ) : upper q = width q * (1+q^4*(1+q^4)/4) := by
  unfold upper width
  ring

variable {Q : ℕ → ℝ} {N : ℕ → ℕ}

theorem Approach.pos (H : Approach Q N q) : 0 < q := lt_of_lt_of_le (by norm_num) H.band.1
theorem Approach.width_pos (H : Approach Q N q) : 0 < width q :=
  sub_pos.mpr (pow_lt_one₀ H.pos.le H.band.2 (by decide))
theorem Approach.low_pos (H : Approach Q N q) : 0 < lower q := by
  rw [lower_eq]
  have hw := H.width_pos
  positivity
theorem Approach.high_pos (H : Approach Q N q) : 0 < upper q := by
  rw [upper_eq]
  have hw := H.width_pos
  positivity
theorem Approach.scale_pos (H : Approach Q N q) : 0 < scaleFactor q := by
  have hw := H.width_pos
  have hq := H.pos
  have h1 := sub_pos.mpr H.band.2
  unfold scaleFactor velocity
  positivity

@[fun_prop] theorem width_cont : Continuous width := by unfold width;fun_prop
@[fun_prop] theorem lower_cont : Continuous lower := by unfold lower width;fun_prop
@[fun_prop] theorem upper_cont : Continuous upper := by unfold upper width;fun_prop
@[fun_prop] theorem scale_cont : Continuous scaleFactor := by unfold scaleFactor velocity width;fun_prop

end Estimates

end
end Landau.Sharp.TriMoment
