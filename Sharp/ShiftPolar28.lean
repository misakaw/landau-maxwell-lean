module
public import Sharp.AlignReflect28
public import Sharp.ShiftLimit28
public import Sharp.MovingEnergy28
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


variable {j : Fin d} {x : Space d}

def off (j : Fin d) (x : Space d) : Space d := x - x j • e j

def rayUnit (u : Space d) : Space d := (Real.sqrt (r2 u))⁻¹ • u

def raySize (j : Fin d) (t : ℝ) (x : Space d) := Real.sqrt (r2 (off j x)) / Real.sqrt t

theorem off_axis (j : Fin d) (x : Space d) : off j x j = 0 := by simp [off,e]

theorem off_sq (j : Fin d) (x : Space d) : r2 (off j x) = r2 x - (x j)^2 := by
  rw [← vdot_self,off,Align.dot_diff,Align.dot_scale,vdot_basis,← off,
    off_axis,mul_zero,sub_zero,Align.dot_swap,off,Align.dot_diff,vdot_self,
    Align.dot_scale,vdot_basis,sq]

theorem rayUnit_sq (u : Space d) : r2 (rayUnit u) ≤ 1 := by
  rw [rayUnit,r2_smul,inv_pow,Real.sq_sqrt (r2_nonneg _)]
  by_cases h : r2 u = 0
  · simp [h]
  rw [inv_mul_cancel₀ h]

theorem rayUnit_axis (j : Fin d) (x : Space d) : rayUnit (off j x) j = 0 := by
  simp [rayUnit,off_axis]

theorem rayUnit_rebuild (u : Space d) : Real.sqrt (r2 u) • rayUnit u = u := by
  rcases (r2_nonneg u).eq_or_lt with h|h
  · have hu : ‖u‖ = 0 := by
      have he := (Walk.norm_sq u).trans_eq h.symm
      nlinarith [norm_nonneg u]
    rw [norm_eq_zero] at hu
    simp [hu,rayUnit]
  · exact smul_inv_smul₀ (Real.sqrt_pos.2 h).ne' u

theorem raySize_nonneg (j : Fin d) (t : ℝ) (x : Space d) : 0 ≤ raySize j t x := by
  unfold raySize
  positivity

theorem raySize_sq (j : Fin d) (ht : 0 < t) (x : Space d) :
    (raySize j t x)^2 = r2 (off j x) / t := by
  rw [raySize,div_pow,Real.sq_sqrt ht.le,Real.sq_sqrt (r2_nonneg _)]

theorem branch_scale [NeZero d] (μ : Measure (Space d)) (j : Fin d) (ht : 0 < t) (x : Space d) (s : ℝ) :
    branch μ j t (x j) (rayUnit (off j x)) (s*raySize j t x) =
      entropyAt (tagLaw μ (x j • e j + s • off j x) 1) t := by
  have he : Real.sqrt t*(s*raySize j t x) = s*Real.sqrt (r2 (off j x)) := by
    have := Real.sqrt_pos.2 ht
    rw [raySize]
    field_simp
  rw [branch,he,mul_smul,rayUnit_rebuild]

#print axioms branch_scale

end Shift

end
end Landau.Sharp
