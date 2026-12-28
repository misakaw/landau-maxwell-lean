module
public import Sharp.Arc28Disk
public import Sharp.Arc28Tree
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

theorem track_bounded (hq : q ∈ Icc (1/2:ℝ) 1) (hN : 0 < N) (i : ℕ) (σ : BoolPattern i) :
    bounded (clock q N i) (track q N i σ) := by
  induction i with
  | zero =>
    rw [track,clock_start hq hN]
    exact bounded_initial
  | succ i ih =>
    let h := lost q N i
    have hh := lost_le hq hN i
    have hv : 1-h ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hh.2,sub_le_self _ hh.1⟩
    have hc := clock_range hq hN i
    have hs : (-boolSign (σ 0)*sine h)^2=1-(1-h)^2 := by
      rw [mul_pow,neg_sq,show (boolSign (σ 0))^2=1 by cases σ 0 <;> norm_num [boolSign],
        sine_sq hh]
      unfold h
      ring
    rw [clock_step hq hN,track]
    simpa only [sub_sub_cancel] using
      (ih (fun j => σ j.succ)).advance ⟨hc.1.le,hc.2⟩ hv hs

theorem terminal_bounded (hq : q ∈ Icc (1/2:ℝ) 1) (hN : 0 < N) (σ : BoolPattern N) :
    bounded q (terminal q N σ) := by
  simpa only [clock_end q hN,terminal] using track_bounded hq hN N σ

theorem det_exact (x δ : ℝ) (w : State) :
    (mat x δ w).det = x^2-(1-δ)^2*((w .lr)^2+(w .li)^2) := by
  simp only [Sym.det,mat]
  ring

theorem bounded.det {w : State} (h : bounded q w) (x δ : ℝ) :
    x^2-(1-δ)^2*(radius q)^2 ≤ (mat x δ w).det := by
  rw [det_exact]
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left h (sq_nonneg _))

#print axioms terminal_bounded
#print axioms bounded.det

end Arc

end
end Landau.Sharp
