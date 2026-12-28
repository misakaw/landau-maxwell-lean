module
public import Sharp.Arc28Transport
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

theorem smooth_root (h : Range (rootQ x) y) : ContDiffAt ℝ ∞ rootQ x := by
  have hp : 0 < rootQ x := by linarith only [h.floor]
  have hh : 1-x ≠ 0 := (Real.sqrt_pos.mp hp).ne'
  exact (contDiffAt_const.sub contDiffAt_id).sqrt hh

theorem smooth_clock (h : Range (rootQ x) y) (hn : 0 < N) (i : ℕ) :
    ContDiffAt ℝ ∞ (fun r => clock (rootQ r) N i) x := by
  have hr := smooth_root h
  have hd : ContDiffAt ℝ ∞ (fun r => clockDen (rootQ r) N i) x := by
    unfold clockDen
    fun_prop
  exact (contDiffAt_const.mul hr).div hd (den_pos h.clock_domain hn i).ne'

theorem smooth_lost (h : Range (rootQ x) y) (hn : 0 < N) (i : ℕ) :
    ContDiffAt ℝ ∞ (fun r => lost (rootQ r) N i) x := by
  have hr := smooth_root h
  have hd : ContDiffAt ℝ ∞ (fun r => clockDen (rootQ r) N (i+1)) x := by
    unfold clockDen
    fun_prop
  exact (contDiffAt_const.sub hr).div hd (den_pos h.clock_domain hn (i+1)).ne'

theorem smooth_sine (h : Range (rootQ x) y) (hn : 0 < N) (i : ℕ) :
    ContDiffAt ℝ ∞ (fun r => sine (lost (rootQ r) N i)) x := by
  have hl := smooth_lost h hn i
  have ht := (lost_le h.clock_domain hn i).2
  exact (hl.mul (contDiffAt_const.sub hl)).sqrt
    (mul_pos (lost_positive h hn i) (by linarith)).ne'

theorem smooth_step {Q H E : ℝ → ℝ} {W : ℝ → State}
    (hq : ContDiffAt ℝ ∞ Q x) (hh : ContDiffAt ℝ ∞ H x)
    (he : ContDiffAt ℝ ∞ E x) (ht : 2-H x ≠ 0)
    (hw : ∀ k, ContDiffAt ℝ ∞ (fun r => W r k) x) (k : Coord) :
    ContDiffAt ℝ ∞ (fun r => step (Q r) (H r) (E r) (W r) k) x := by
  cases k <;>
    simp only [step,jets,Jet.eval,r₁,i₁,r₂,i₂,dr₁,di₁,dr₂,di₂,dsource,source] <;>
    fun_prop (disch := first | assumption | norm_num)

theorem smooth_track (h : Range (rootQ x) y) (hn : 0 < N)
    (i : ℕ) (σ : BoolPattern i) (k : Coord) :
    ContDiffAt ℝ ∞ (fun r => track (rootQ r) N i σ k) x := by
  induction i generalizing k with
  | zero => exact contDiffAt_const
  | succ i ih =>
    have ht := (lost_le h.clock_domain hn i).2
    exact smooth_step (smooth_clock h hn i) (smooth_lost h hn i)
      (contDiffAt_const.mul (smooth_sine h hn i)) (by linarith)
      (ih (fun j => σ j.succ)) k

theorem smooth_sample (h : Range (rootQ x) y) (hn : 0 < N)
    (i : Fin (count N)) (k : Coord) :
    ContDiffAt ℝ ∞ (fun r => sample N r i k) x :=
  smooth_track h hn N _ k

#print axioms smooth_sample

end Arc

end
end Landau.Sharp
