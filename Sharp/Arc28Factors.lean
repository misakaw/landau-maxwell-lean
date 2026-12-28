module
public import Sharp.Arc28SpeedGrid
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


structure Changes (x z : ℝ) (Q H E : ℝ → ℝ) : Prop where
  clock : Speed x z Q (-Q x*(1-Q x))
  loss : Speed x z H (Q x*(1-H x)*H x)
  sign : Speed x z E (Q x*(1-H x)^2/(2-H x)*E x)

variable {Q H E : ℝ → ℝ}

namespace Changes

theorem first (h : Changes x z Q H E) :
    Speed x z (fun r => H r*r₁ (H r)) (H x*dr₁ (Q x) (H x)) := by
  apply (h.loss.mul ((Speed.const 2).sub h.loss).neg).change
  unfold dr₁
  ring

theorem second (h : Changes x z Q H E) :
    Speed x z (fun r => H r*r₂ (H r)) (H x*dr₂ (Q x) (H x)) := by
  have hv := (Speed.const 1).sub h.loss
  have hr := ((Speed.const 2).sub h.loss).neg
  apply (h.loss.mul (hr.mul ((Speed.const 1).add ((hv.pow 2).scale 2)))).change
  unfold dr₂
  norm_num
  ring

theorem turn (h : Changes x z Q H E) :
    Speed x z (fun r => E r*i₁ (H r)) (E x*di₁ (Q x) (H x)) := by
  apply (h.sign.mul ((Speed.const 1).sub h.loss)).change
  unfold di₁
  ring

theorem doubleTurn (h : Changes x z Q H E) :
    Speed x z (fun r => E r*i₂ (H r)) (E x*di₂ (Q x) (H x)) := by
  have hv := (Speed.const 1).sub h.loss
  apply (h.sign.mul ((hv.pow 3).scale 2)).change
  unfold di₂
  norm_num
  ring

theorem forcing (h : Changes x z Q H E) :
    Speed x z (fun r => H r*source (Q r) (H r)) (H x*dsource (Q x) (H x)) := by
  have hv := (Speed.const 1).sub h.loss
  have he : (fun r => H r*source (Q r) (H r)) =
      fun r => (Q r)^8*((1-H r)^2-(1-H r)^8)/3 := by
    funext r
    unfold source
    ring
  rw [he]
  apply (((h.clock.pow 8).mul ((hv.pow 2).sub (hv.pow 8))).div_const 3).change
  unfold dsource source
  norm_num
  ring

end Changes

theorem changes_grid (h : Range (rootQ x) y) {N : ℕ} (hn : 0 < N) (i : ℕ) (c : ℝ) :
    Changes x (omega (rootQ x)) (fun r => clock (rootQ r) N i)
      (fun r => lost (rootQ r) N i) (fun r => signedSine c (lost (rootQ r) N i)) :=
  ⟨speed_clock h hn i,speed_lost h hn i,speed_signed h hn i c⟩

#print axioms Changes.forcing
#print axioms Changes.doubleTurn

end Arc

end
end Landau.Sharp
