module
public import Sharp.CenterWidths28
public import Sharp.Rill29Realize
public import Sharp.Crate29Axis
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Facet
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open BeamModel (beta)
open Vista (Strip clock damp normFactor)
open Crate (radius)
variable {q : ℕ} {T t δ v j ξ : ℝ}

theorem short_clock (ht : 0 < t) (hy : scale t ≤ 1/10)
    (hj : j ∈ Icc (0:ℝ) (1/3)) : clock j t ≤ 103/100*scale t := by
  have hs := Rectangle.positive ht
  have hh := Center.tangent_scale ht.le
  have hb := (div_le_iff₀ hs).mp (Vista.travelTime_range ht hy).2
  have hl : (1-scale t)*(1+2*j*t) ≤ damp (1-j) t := by
    rw [← Vista.damp_one,sub_eq_add_neg,← Vista.damp_add]
    apply mul_le_mul_of_nonneg_left _ (Vista.damp_pos _ _).le
    rw [damp,show -2*(-j)*t = 2*j*t by ring,add_comm]
    exact Real.add_one_le_exp _
  have he : 2*t*(1-scale t)-scale t ≥ -(211/400)*scale t^2 := by
    linarith only [hh,mul_le_mul_of_nonneg_right hb hs.le]
  have hq : 0 < 1-j := by linarith only [hj.2]
  rw [clock,div_le_iff₀ hq]
  have ha := mul_le_mul_of_nonneg_left he hj.1
  have hc := mul_le_mul_of_nonneg_left hj.2 (sq_nonneg (scale t))
  have hd := mul_le_mul_of_nonneg_left hj.2 hs.le
  have hf := mul_le_mul_of_nonneg_right hy hs.le
  linarith only [ha,hc,hd,hf,hl,hs]

theorem actual_width (hu : Strip d T δ v) (hξ : ξ ∈ Ioc 0 (scale T)) :
    Intrinsic.width d ξ ∈ Ioc (0:ℝ) (radius*(1-8*v)) := by
  have hi : ξ ∈ Ioo (0:ℝ) 1 := ⟨hξ.1,hξ.2.trans_lt (Hinge.scale_valid hu.time).2⟩
  have h := short_clock (Arch.time_pos hi)
    (by rw [Arch.scale_time hi.2]; exact hξ.2.trans hu.short)
    (Ioc_subset_Icc_self (Rectangle.small hu.dim))
  rw [Arch.scale_time hi.2] at h
  refine ⟨Intrinsic.width_pos hu.dim hi,h.trans ?_⟩
  unfold radius
  linarith only [hu.hi,hξ.2]

theorem rectangle (hu : Strip d T δ v) (hξ : ξ ∈ Ioc 0 (scale T)) :
    let s := Intrinsic.width d ξ
    s ∈ Ioc (0:ℝ) radius ∧ v ∈ Icc (0:ℝ) (1/8) ∧
    ∃ t ∈ Icc (0:ℝ) radius, s = t*(1-8*v) := by
  have hs := actual_width hu hξ
  have hy := Rectangle.positive hu.time
  have hv := hu.pos
  have ha : 0 < 1-8*v := by linarith only [hu.hi,hy]
  have hr : 0 < radius := by norm_num [radius]
  exact ⟨⟨hs.1,hs.2.trans (mul_le_of_le_one_right hr.le (by linarith))⟩,
    ⟨hv.le,by linarith⟩,Intrinsic.width d ξ/(1-8*v),⟨div_nonneg hs.1.le ha.le,(div_le_iff₀ ha).mpr hs.2⟩,
    (div_mul_cancel₀ _ ha.ne').symm⟩

#print axioms rectangle

end Facet
end
end Landau.Sharp
