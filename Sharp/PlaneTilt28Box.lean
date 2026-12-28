module
public import Sharp.PlaneTilt28Size
public import Sharp.ShiftAbsorb28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneTilt

open PlaneMix PlaneAxis PlaneBox PlaneHeat

variable {x y p : ℝ}


variable {ε δ : ℝ} {j : Fin 2} {v : Space 2}

/-- A test on one label for a prescribed matrix, with no ambient measure. -/
structure Screen (ε : ℝ) (j : Fin 2) (t δ : ℝ) (v : Space 2) : Prop where
  time : 0 < t
  upper : t ≤ 1/2
  left : 5*ε/3 < scale t
  inner : ε < δ
  region : PlaneHeat.Window (scale t) δ
  radial : scale t * (2+r2 v) < 58
  side : (scale t)^3/250 < r2 (Shift.off j v) ∧ r2 (Shift.off j v) < 55*scale t
  smooth : DifferentiableAt ℝ (pointEntropy j δ t v) 1
  gain : threshold j (u t) (scale t) (δ/scale t) v < deriv (pointEntropy j δ t v) 1

/-- A closed compact enclosure. The tests themselves have strict inequalities. -/
def enclosure (ε : ℝ) : Set (ℝ × ℝ × Space 2) :=
  Icc (5*ε/6) (1/2) ×ˢ Icc ε (9/400) ×ˢ Metric.closedBall 0 (Real.sqrt (35/ε))

theorem compact (ε : ℝ) : IsCompact (enclosure ε) :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))

theorem Screen.mem (h : Screen ε j t δ v) (hε : 0 < ε) : (t,δ,v) ∈ enclosure ε := by
  have hx := (scale_range h.time).1
  have hn := r2_nonneg v
  have he := Shift.scale_top t
  refine ⟨⟨by linarith only [he,h.left],h.upper⟩,⟨h.inner.le,h.region.2.2.2.le⟩,?_⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  apply Real.le_sqrt_of_sq_le
  apply (Walk.norm_sq _).trans
  rw [le_div_iff₀ hε]
  linarith only [h.radial,mul_le_mul_of_nonneg_right h.left.le hn,hx]

theorem screen_of_speed (ht : 0 < t) (hx : 5*ε/3 < scale t) (hδ : ε < δ)
    (hw : PlaneHeat.Window (scale t) δ)
    (hs : DifferentiableAt ℝ (pointEntropy j δ t v) 1)
    (hg : threshold j (u t) (scale t) (δ/scale t) v < deriv (pointEntropy j δ t v) 1)
    (hb : (deriv (pointEntropy j δ t v) 1)^2 ≤ 2*(r2 (Shift.off j v)/scale t)) :
    Screen ε j t δ v := by
  have h := (scale_range ht).1
  have hd := sector_of_window (y:=δ/scale t) ht (by rwa [mul_div_cancel₀ _ h.ne'])
  obtain ⟨hl,hr,ha⟩ := bounds h (div_nonneg (r2_nonneg _) h.le) (r2_nonneg v)
    ((min_cost hd j v).trans_lt hg) hb
  exact ⟨ht,(heading hd).1.trans cutoff_upper,hx,hδ,hw,ha,
    ⟨by linarith only [(lt_div_iff₀ h).mp hl],(div_lt_iff₀ h).mp hr⟩,hs,hg⟩

#print axioms compact
#print axioms Screen.mem
#print axioms screen_of_speed

end PlaneTilt

end
end Landau.Sharp
