module
public import Sharp.ThinPhysical28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Thin

open Landau.Dynamics Landau.Velocity.Atom


open Landau.Paper.TwoBeamAudit

variable {w : Space d} {f : ℝ → Space d → ℝ}

/-- The spatial second-moment matrix is the identity. -/
theorem unit_direction (h : Isotropic μ) (w : Space d) :
    (∫ v, (vdot w v)^2 ∂μ) = r2 w := by
  have h1 := Mean.univ fun i => Mean.univ fun j =>
    (h.mean_raw i j).scale (w i * w j)
  have he (v : Space d) : (vdot w v)^2 =
      ∑ i, ∑ j, w i * w j * (v i * v j) := by
    rw [vdot,sq,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [he]
  rw [h1.value,r2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · change w i * w i * diagonal μ i = _
    rw [h.unit,mul_one,sq]
  · intro j _ hj
    rw [h.diagonalized i j hj.symm,mul_zero]
  simp

theorem isotropic_away (hd : 2 ≤ d) (h : Isotropic μ) (hb : b ≤ 1) : Away μ b := by
  intro w hw
  rw [transverse_eq h.normalized,unit_direction h,hw]
  exact (mul_le_mul_of_nonneg_left hb (order_pos hd).le).trans_eq (mul_one _)

def supD (d : ℕ) (b t : ℝ) : ℝ≥0∞ :=
  ⨆ (f : ℝ → Space d → ℝ) (_ : testData f)
    (_ : Away (densityMeasure (f 0)) b), Paper.production (f t)

def restricted (d : ℕ) (b t : ℝ) := (Real.exp (2*t)-1)*(supD d b t).toReal

theorem sup_finite (hd : 2 ≤ d) (ht : 0 < t) (b : ℝ) : supD d b t ≠ ⊤ := by
  apply ne_top_of_le_ne_top (fixed_time_bounds (static_estimate hd) hd ht).1
  rw [← same_production hd ht]
  exact iSup_le fun f => iSup_le fun hf => iSup_le fun _ =>
    le_iSup_of_le f (le_iSup_of_le hf le_rfl)

theorem smooth_isotropic (hd : 2 ≤ d) (ht : 0 < t) (hb : b ≤ 1)
    (hf : SmoothDatum f) (hi : Isotropic (densityMeasure (f 0))) :
    closedD (f t) ≤ supD d b t := by
  let g := ballDensity (densityPath f)
  have he : g 0 = f 0 := (hf.slices 0 le_rfl).ballDensity_eq rfl le_rfl hf.smooth.continuous
  have hg : testData g := (same_class hd).mpr (JQHL.from_smooth hf)
  have ha : Away (densityMeasure (g 0)) b := by rw [he]; exact isotropic_away hd hi hb
  refine le_iSup_of_le g (le_iSup_of_le hg (le_iSup_of_le ha ?_))
  rw [Paper.production_eq (hg.1.slices t ht.le),
    ← closedD_congr ((JQHL.joint_version hf.toDensitySolution).2 t ht.le)]

#print axioms smooth_isotropic

end Thin

end
end Landau.Sharp
