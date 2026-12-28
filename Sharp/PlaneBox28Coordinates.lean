module
public import Sharp.PlaneBox28Test
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneBox

open PlaneMix PlaneAxis

variable {x y z p q w : ℝ}


def proj (p y : ℝ) :=
  2*p^2 / width p + 2*y*p^2 / factor p y
def infoGap (p y : ℝ) := fisherN p y / (width p * det p y * factor p y)
def speedBound (p y : ℝ) := resN p y / (factor p y * (1+p^2))
def gap (p y : ℝ) := room p y / (width p * factor p y * factor p (-y))

theorem interval (ht : 0 < t) : 0 < u t ∧ u t < 1 := by
  rw [u]
  exact ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (by linarith)⟩

theorem power (t : ℝ) : R t = (u t)^4 :=
  (thermal_two t).symm.trans (Blur.Plane.thermal (u:=u t) rfl)

theorem var_id (t y : ℝ) :
    variance (1-y) t = width (u t) * factor (u t) y := by
  unfold variance blend C E width factor
  rw [power]
  ring

theorem proj_id (ht : 0 < t) (hy : y ≤ 1) :
    projection (1-y) t = proj (u t) y := by
  obtain ⟨hp,hu⟩ := interval ht
  have hw := positive_width hp hu
  have hf := positive_factor hp hu hy
  rw [PlaneMix.projection,var_id,proj,halfRate,blend,power]
  field_simp
  unfold width factor
  ring

theorem band_id (t y : ℝ) :
    lower (1-y) t = (1-u t)*(1-y*band (u t)) := by
  unfold lower PlaneAxis.s B band
  rw [power]
  ring

theorem excess_id (ht : 0 < t) (hy : y ≤ 1) (hz : y^2 ≤ 1) :
    excess (1-y) t = infoGap (u t) y := by
  obtain ⟨hp,hu⟩ := interval ht
  have hw := positive_width hp hu
  have hf := positive_factor hp hu hy
  have hd := positive_det hp hu hz
  have hc := sub_pos.mpr hu
  have h₀ : lower (1-y) t*lower (2-(1-y)) t = (1-u t)^2 * det (u t) y := by
    rw [show 2-(1-y)=1-(-y) by ring,band_id,band_id,det]
    ring
  rw [excess,information,h₀,var_id,infoGap,PlaneAxis.s,M,power,sub_sub_cancel]
  field_simp
  unfold width det factor fisherN
  unfold width band
  ring

#print axioms proj_id
#print axioms excess_id

end PlaneBox

end
end Landau.Sharp
