module
public import Sharp.SplitHeat29FlameEdge
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Flame
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.CoreFlame
open Band (mix Flat mix_sq mix_le wall wall_input elapsed ratio high major
  profile weightsAt scheme valid positive_weight match_weight vertex cold_info
  principal H0 H0_deriv width portion portion_eq tangent_sq)
namespace Tray

structure Along (p : Tray) (f k : ℝ → ℝ) : Prop where
  rH : Flat fun z => p.r (k z)*p.H (f z)
  rh : Flat fun z => p.r (k z)*p.h (f z)
  L : Flat fun z => p.small (f z) (k z)
  c : Flat fun z => p.first (f z) (k z)
  M : Flat fun z => p.M (f z)*p.l (k z)
  b : Flat fun z => p.second (f z) (k z)
  N : Flat fun z => p.N (f z)*p.l (k z)

namespace Along
variable {p : Tray} {f k : ℝ → ℝ} {x y z : ℝ}

theorem sweep (e : Along p f k) (hp : p.Good) (hxy : x < y)
    (hx : p.Enough (f x) (k x)) (hy : p.Enough (f y) (k y))
    (hf : ∀ z ∈ Icc x y, f z ∈ Icc (1/10:ℝ) (1/4))
    (hk : ∀ z ∈ Icc x y, k z ∈ Icc (2:ℝ) 3)
    (hz : z ∈ Icc x y) : p.Enough (f z) (k z) := by
  obtain ⟨t,ht,rfl⟩ := Band.split hz hxy
  have cx := left_mem_Icc.mpr hxy.le
  have cy := right_mem_Icc.mpr hxy.le
  obtain ⟨rx,lx⟩ := hp.prices (hk x cx)
  obtain ⟨ry,ly⟩ := hp.prices (hk y cy)
  obtain ⟨ax,bx,dx⟩ := hp.denom (hf x cx)
  obtain ⟨ay,by',dy⟩ := hp.denom (hf y cy)
  have h₁ := e.rH.square e.rh ht (mul_pos rx ax) (mul_pos ry ay)
  have h₂ := e.c.square e.M ht (mul_pos bx lx) (mul_pos by' ly)
  have h₃ := e.b.square e.N ht (mul_pos dx lx) (mul_pos dy ly)
  have hj : 0 ≤ p.j*(1-p.j) :=
    mul_nonneg hp.hj.1.le (by linarith only [hp.hj.2])
  have hh : p.total (f (Band.mix t x y)) (k (Band.mix t x y)) ≤
      Band.mix t (p.total (f x) (k x)) (p.total (f y) (k y)) := by
    rw [hp.representation (hf _ hz) (hk _ hz), hp.representation (hf x cx) (hk x cx),
      hp.representation (hf y cy) (hk y cy)]
    refine (add_le_add (add_le_add (add_le_add h₁ (e.L t x y).le) (mul_le_mul_of_nonneg_left h₂ hj))
      h₃).trans (le_of_eq ?_)
    unfold Band.mix
    ring
  unfold Enough at *
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg p.U)).trans ?_
  convert mix_le ht hx hy using 1
  unfold Band.mix
  ring
end Along
end Tray

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
