module
public import Sharp.Arc28Chain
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


/-- The terminal damping q = exp(-t) belongs to [1/2,1]. The grid
is uniform in exp(t), so that exp(-time) is a rational function. -/
def clockDen (q : ℝ) (N i : ℕ) := (N:ℝ)*q+(i:ℝ)*(1-q)
def clock (q : ℝ) (N i : ℕ) := (N:ℝ)*q/clockDen q N i
def lost (q : ℝ) (N i : ℕ) := (1-q)/clockDen q N (i+1)
def sine (h : ℝ) := Real.sqrt (h*(2-h))

variable {N : ℕ}

theorem den_pos (hq : q ∈ Icc (1/2:ℝ) 1) (hN : 0 < N) (i : ℕ) :
    0 < clockDen q N i := by
  have hp : 0 < q := by linarith only [hq.1]
  have hi : 0 ≤ 1-q := sub_nonneg.mpr hq.2
  unfold clockDen
  positivity

theorem clock_range (hq : q ∈ Icc (1/2:ℝ) 1) (hN : 0 < N) (i : ℕ) :
    clock q N i ∈ Ioc (0:ℝ) 1 := by
  have hp : 0 < q := by linarith only [hq.1]
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hd := den_pos hq hN i
  exact ⟨div_pos (by positivity) hd,(div_le_one hd).mpr
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hq.2)))⟩

theorem lost_range (hq : q ∈ Icc (1/2:ℝ) 1) (hN : 0 < N) (i : ℕ) :
    lost q N i ∈ Icc (0:ℝ) (1/N) := by
  have hi := sub_nonneg.mpr hq.2
  have hd := den_pos hq hN (i+1)
  refine ⟨div_nonneg hi hd.le,(div_le_div_iff₀ hd (by positivity : 0 < (N:ℝ))).mpr ?_⟩
  rw [one_mul,mul_comm,clockDen]
  exact (mul_le_mul_of_nonneg_left (show 1-q ≤ q by linarith [hq.1])
    (Nat.cast_nonneg N)).trans (le_add_of_nonneg_right (mul_nonneg (by positivity) hi))

theorem clock_start (hq : q ∈ Icc (1/2:ℝ) 1) (hN : 0 < N) : clock q N 0 = 1 := by
  have hp : 0 < q := by linarith only [hq.1]
  have hd : (N:ℝ)*q ≠ 0 := by positivity
  simp only [clock,clockDen,Nat.cast_zero,zero_mul,add_zero,div_self hd]

theorem clock_end (q : ℝ) (hN : 0 < N) : clock q N N = q := by
  rw [clock,clockDen,show (N:ℝ)*q+N*(1-q)=N by ring,mul_div_cancel_left₀ _ (by positivity)]

theorem clock_step (hq : q ∈ Icc (1/2:ℝ) 1) (hN : 0 < N) (i : ℕ) :
    clock q N (i+1) = clock q N i*(1-lost q N i) := by
  have ha := den_pos hq hN i
  have hb := den_pos hq hN (i+1)
  have hc : clockDen q N (i+1) = clockDen q N i+(1-q) := by
    unfold clockDen
    rw [Nat.cast_succ]
    ring
  unfold clock lost
  field_simp
  rw [hc]
  ring

theorem sine_sq (hh : h ∈ Icc (0:ℝ) 1) : sine h ^ 2 = h*(2-h) :=
  Real.sq_sqrt (mul_nonneg hh.1 (by linarith [hh.2]))

#print axioms clock_step

end Arc

end
end Landau.Sharp
