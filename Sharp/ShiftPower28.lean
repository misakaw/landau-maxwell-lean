module
public import Sharp.ShiftFrame28
public import Landau.Similarity
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Shift

open Landau.Dynamics Landau.Velocity.Atom

variable (n v : Space d)

def size (n v : Space d) := Real.sqrt (1+r2 n+r2 v)

theorem size_sq : size n v ^ 2 = 1+r2 n+r2 v :=
  Real.sq_sqrt (by linarith only [r2_nonneg n,r2_nonneg v])

theorem size_six : size n v ^ 6 = (1+r2 n+r2 v)^3 := by
  rw [show 6 = 2*3 by decide, pow_mul, size_sq]

theorem size_ge : 1 ≤ size n v :=
  Real.one_le_sqrt.mpr (by linarith only [r2_nonneg n,r2_nonneg v])

theorem size_coord (i : Fin d) : |n i| ≤ size n v ∧ |v i| ≤ size n v := by
  have h₁ := Conservation.coordinate_abs_le_sqrt_r2 n i
  have h₂ := Conservation.coordinate_abs_le_sqrt_r2 v i
  exact ⟨h₁.trans (Real.sqrt_le_sqrt (by linarith only [r2_nonneg v])),
    h₂.trans (Real.sqrt_le_sqrt (by linarith only [r2_nonneg n]))⟩

theorem size_dot : |vdot v n| ≤ size n v ^ 2 := by
  rw [size_sq]
  have h : |vdot v n| ≤ r2 n+r2 v := by
    rw [vdot,r2,r2,← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (n i+v i)],by nlinarith [sq_nonneg (n i-v i)]⟩
  linarith only [h]

theorem size_second : |vdot v n ^ 2 - r2 v| ≤ size n v ^ 4 := by
  have hs : r2 v ≤ size n v ^ 2 := by rw [size_sq]; linarith only [r2_nonneg n]
  have ht := hs.trans (pow_le_pow_right₀ (size_ge n v) (show 2 ≤ 4 by decide))
  have hd := pow_le_pow_left₀ (abs_nonneg _) (size_dot n v) 2
  rw [sq_abs,← pow_mul,show (2:ℕ)*2 = 4 by decide] at hd
  exact abs_le.mpr ⟨by linarith only [ht,sq_nonneg (vdot v n)],
    by linarith only [hd,r2_nonneg v]⟩

#print axioms size_second

end Shift

end
end Landau.Sharp
