module
public import Sharp.Arc28Sample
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


/-- Derivative in the parameter x, with the numerator measured in units of z. -/
def Speed (x z : ℝ) (F : ℝ → ℝ) (s : ℝ) : Prop := HasDerivAt F (s/z) x

namespace Speed

variable {F G : ℝ → ℝ}

theorem change (hf : Speed x z F s) (hu : s = t) : Speed x z F t := hu ▸ hf

theorem const (c : ℝ) : Speed x z (fun _ => c) 0 := by
  unfold Speed
  rw [zero_div]
  exact hasDerivAt_const _ _

theorem self (hz : z ≠ 0) : Speed x z (fun r => r) z := by
  unfold Speed
  rw [div_self hz]
  exact hasDerivAt_id' _

theorem add (hf : Speed x z F s) (hg : Speed x z G t) :
    Speed x z (fun r => F r+G r) (s+t) := by
  rw [Speed,add_div]
  exact HasDerivAt.add hf hg

theorem sub (hf : Speed x z F s) (hg : Speed x z G t) :
    Speed x z (fun r => F r-G r) (s-t) := by
  rw [Speed,sub_div]
  exact HasDerivAt.sub hf hg

theorem neg (hf : Speed x z F s) : Speed x z (fun r => -F r) (-s) := by
  rw [Speed,neg_div]
  exact HasDerivAt.neg hf

theorem mul (hf : Speed x z F s) (hg : Speed x z G t) :
    Speed x z (fun r => F r*G r) (s*G x+F x*t) := by
  unfold Speed at *
  convert hf.mul hg using 1
  ring

theorem scale (hf : Speed x z F s) (c : ℝ) :
    Speed x z (fun r => c*F r) (c*s) :=
  ((const c).mul hf).change (by ring)

theorem div (hf : Speed x z F s) (hg : Speed x z G t) (hp : G x ≠ 0) :
    Speed x z (fun r => F r/G r) ((s*G x-F x*t)/(G x)^2) := by
  unfold Speed at *
  convert hf.div hg hp using 1
  ring

theorem div_const (hf : Speed x z F s) (c : ℝ) :
    Speed x z (fun r => F r/c) (s/c) := by
  unfold Speed at *
  convert hf.div_const c using 1
  ring

theorem pow (hf : Speed x z F s) (n : ℕ) :
    Speed x z (fun r => (F r)^n) (n*(F x)^(n-1)*s) := by
  unfold Speed at *
  convert hf.pow n using 1
  ring

theorem sqrt (hf : Speed x z F s) (hp : F x ≠ 0) :
    Speed x z (fun r => Real.sqrt (F r)) (s/(2*Real.sqrt (F x))) := by
  unfold Speed at *
  convert hf.sqrt hp using 1
  ring

end Speed

theorem speed_root (h : Range (rootQ x) y) :
    Speed x (omega (rootQ x)) rootQ (-rootQ x*(1-rootQ x)) := by
  have hp : 0 < rootQ x := by linarith only [h.floor]
  have hh : 1-x ≠ 0 := (Real.sqrt_pos.mp hp).ne'
  apply (((Speed.const 1).sub (Speed.self h.speed.ne')).sqrt hh).change
  change (0-omega (rootQ x))/(2*rootQ x) = _
  unfold omega
  field_simp
  ring

#print axioms speed_root

end Arc

end
end Landau.Sharp
