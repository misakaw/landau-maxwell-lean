module
public import Sharp.PlaneTilt28Continuous
public import Sharp.PlaneTilt28Witness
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


open Landau.Dynamics Landau.Velocity.Atom
variable {ε δ : ℝ} {j : Fin 2} {v : Space 2}

def admissible (ε : ℝ) (j : Fin 2) : Set Parameters :=
  enclosure ε ∩ {p : Parameters |
    5*ε/3 ≤ scale p.1 ∧ scale p.1 ≤ 3/25 ∧
    5/4*(scale p.1)^3 ≤ p.2.1 ∧ p.2.1 ≤ scale p.1*(3/5-4*scale p.1) ∧
    scale p.1*(2+r2 p.2.2) ≤ 58 ∧
    (scale p.1)^3/250 ≤ r2 (Shift.off j p.2.2) ∧
    r2 (Shift.off j p.2.2) ≤ 55*scale p.1}

theorem admissible_compact (ε : ℝ) (j : Fin 2) : IsCompact (admissible ε j) := by
  unfold admissible
  apply (compact ε).inter_right
  simp only [ofPred_and]
  repeat' apply IsClosed.inter
  all_goals
    apply isClosed_le <;> (try simp only [scale,Shift.off,r2]) <;> fun_prop

theorem Screen.admissible_mem (ha : Screen ε j t δ v) (hε : 0 < ε) :
    (t,δ,v) ∈ admissible ε j :=
  ⟨ha.mem hε,ha.left.le,ha.region.1.le,ha.region.2.1.le,ha.region.2.2.1.le,
    ha.radial.le,ha.side.1.le,ha.side.2.le⟩

theorem subset_strip (hε : 0 < ε) (j : Fin 2) : admissible ε j ⊆ strip := by
  intro p hp
  have ht : 5*ε/6 ≤ p.1 := hp.1.1.1
  have hd : p.2.1 ∈ Icc ε (9/400) := hp.1.2.1
  exact ⟨(by linarith only [hε,ht]),hp.2.2.1,hε.trans_le hd.1,hd.2.trans_lt (by norm_num)⟩

def excess (j : Fin 2) (h : ℝ) (p : Parameters) :=
  gain j p.1 p.2.1 h p.2.2 - h/6*(r2 (Shift.off j p.2.2)/scale p.1)

theorem continuous_excess (hε : 0 < ε) (j : Fin 2) (h : ℝ) :
    ContinuousOn (excess j h) (admissible ε j) := by
  have hc := (gain_continuous j h).mono (subset_strip hε j)
  have hs (p : Parameters) (hp : p ∈ admissible ε j) : scale p.1 ≠ 0 :=
    (scale_range (subset_strip hε j hp).1).1.ne'
  unfold excess
  refine hc.sub (continuousOn_const.mul (ContinuousOn.div ?_ ?_ hs))
  · unfold r2 Shift.off
    fun_prop
  unfold scale
  fun_prop

theorem Screen.excess_gt (ha : Screen ε j t δ v) (hε : 0 < ε) (hr : Steps r)
    (hh : h ∈ Ioc 0 r) : 3*h*ε/20 < excess j h (t,δ,v) := by
  have h₁ := ha.finite_gain hε hr hh
  have h₂ : 3*ε/20 < 9/200*scale t*(2+r2 v) := by
    linarith only [ha.left,mul_nonneg (scale_range ha.time).1.le (r2_nonneg v)]
  unfold price at h₁
  simp only [excess]
  linarith only [h₁,mul_lt_mul_of_pos_left h₂ hh.1]

#print axioms admissible_compact
#print axioms continuous_excess
#print axioms Screen.excess_gt

end PlaneTilt

end
end Landau.Sharp
