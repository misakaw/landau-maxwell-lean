module
public import Sharp.Arc28Speed
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


variable {N : ℕ}

theorem speed_clockDen (h : Range (rootQ x) y) (N i : ℕ) :
    Speed x (omega (rootQ x)) (fun r => clockDen (rootQ r) N i)
      (((i:ℝ)-N)*rootQ x*(1-rootQ x)) := by
  have hh := speed_root h
  exact ((hh.scale N).add (((Speed.const 1).sub hh).scale i)).change (by ring)

theorem speed_clock (h : Range (rootQ x) y) (hn : 0 < N) (i : ℕ) :
    Speed x (omega (rootQ x)) (fun r => clock (rootQ r) N i)
      (-clock (rootQ x) N i*(1-clock (rootQ x) N i)) := by
  have hp := den_pos h.clock_domain hn i
  apply (((speed_root h).scale N).div (speed_clockDen h N i) hp.ne').change
  unfold clock
  field_simp
  unfold clockDen
  ring

theorem speed_lost (h : Range (rootQ x) y) (hn : 0 < N) (i : ℕ) :
    Speed x (omega (rootQ x)) (fun r => lost (rootQ r) N i)
      (clock (rootQ x) N i*(1-lost (rootQ x) N i)*lost (rootQ x) N i) := by
  have hp := den_pos h.clock_domain hn (i+1)
  apply (((Speed.const 1).sub (speed_root h)).div (speed_clockDen h N (i+1)) hp.ne').change
  rw [← clock_step h.clock_domain hn]
  unfold clock lost
  field_simp
  unfold clockDen
  ring

theorem lost_positive (h : Range q y) (hn : 0 < N) (i : ℕ) :
    0 < lost q N i := div_pos (sub_pos.mpr h.lt) (den_pos h.clock_domain hn (i+1))

theorem speed_sine {H : ℝ → ℝ} (hh : Speed x z H (q*(1-H x)*H x))
    (hp : 0 < H x) (hl : H x ≤ 1) :
    Speed x z (fun r => sine (H r)) (q*(1-H x)^2/(2-H x)*sine (H x)) := by
  have ht : 0 < 2-H x := by linarith
  have hu := mul_pos hp ht
  have hs := Real.sqrt_pos.mpr hu
  apply ((hh.mul ((Speed.const 2).sub hh)).sqrt hu.ne').change
  unfold sine
  rw [div_eq_iff (by positivity : 2*Real.sqrt (H x*(2-H x)) ≠ 0)]
  rw [mul_assoc _ (Real.sqrt _) (2*Real.sqrt _),mul_left_comm (Real.sqrt _) 2,← sq,Real.sq_sqrt hu.le]
  field_simp
  ring

def signedSine (c h : ℝ) := c*sine h

theorem speed_signed (h : Range (rootQ x) y) (hn : 0 < N) (i : ℕ) (c : ℝ) :
    Speed x (omega (rootQ x)) (fun r => signedSine c (lost (rootQ r) N i))
      (clock (rootQ x) N i*(1-lost (rootQ x) N i)^2/(2-lost (rootQ x) N i)*
        signedSine c (lost (rootQ x) N i)) := by
  have hh := speed_sine (speed_lost h hn i) (lost_positive h hn i) (lost_le h.clock_domain hn i).2
  exact (hh.scale c).change (by unfold signedSine; ring)

#print axioms speed_clock
#print axioms speed_signed

end Arc

end
end Landau.Sharp
