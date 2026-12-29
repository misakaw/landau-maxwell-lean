module
public import Sharp.SplitHeat29ArcTime
public import Sharp.SmoothCore
public import Sharp.ChordTransport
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

namespace Arc
open Turn Two Landau.Velocity.Walk BeamModel Rectangle
variable {t s j c g a h z u k L : ℝ}
open Chord
variable {δ : ℝ}

theorem low (d : ℕ) (δ t : ℝ) :
    bandClock d δ t = scale t-(1-δ)*driftWidth d t := by
  rw [band_expansion,driftWidth]
  ring

theorem high (hd : 2 ≤ d) (t : ℝ) :
    bandClock d ((d:ℝ)/order d) t = scale t+beta d*driftWidth d t := by
  have hp := order_pos hd
  rw [low]
  unfold beta
  field_simp
  unfold order
  ring

theorem denom (hd : 2 ≤ d) (ht : 0 < t) (hδ : δ ∈ Icc (0:ℝ) 1) :
    0 < scale t-(1-δ)*driftWidth d t ∧ 0 < scale t+beta d*driftWidth d t := by
  have h0 := positive ht
  have h1 := angular_nonneg hd ht.le
  have h2 := (angular_gap hd ht.le).1
  have hd0 : 0 ≤ driftWidth d t := by linarith only [h1,h2]
  have h3 := j_pos hd
  exact ⟨by rw [← low];exact bandClock_pos_of_pos hd hδ.1 hδ.2 ht,by positivity⟩

theorem equilibrium (hd : 2 ≤ d) (t : ℝ) :
    thermalFactor d t = (1-scale t)^2*decay (beta d) t^2 := by
  rw [thermalFactor,speed hd,scale,sub_sub_cancel,decay,sq,sq,← Real.exp_add,← Real.exp_add,
    ← Real.exp_add]
  congr 1
  ring

theorem regular_min (hv : MomentFlow ν) (n : ℕ) (hm : MinDiffusion (ν 0) δ) :
    MinDiffusion (regularPath ν n 0) δ := by
  have hq := order_pos hv.dim
  refine ⟨hm.1,hm.2.1,?_⟩
  intro i
  have h := (le_div_iff₀ hq).mp (hm.2.2 i)
  rw [diffusivity,regularPath_temp hv,sourceTemperature,le_div_iff₀ hq]
  have hr := rescaling_reg n
  have hh : (d:ℝ) = order d+1 := by unfold order;ring
  have hx := mul_le_mul_of_nonneg_right h (sq_nonneg (regR n))
  have hz := mul_nonneg (sub_nonneg.mpr hm.2.1) (mul_pos hr.2.1 hq).le
  rw [show (regR n)^2 = 1-regS n by linarith only [hr.2.2] ] at hx
  rw [show (regR n)^2 = 1-regS n by linarith only [hr.2.2] ]
  rw [hh] at hx ⊢
  linarith only [hx,hz]

#print axioms denom
#print axioms equilibrium
#print axioms regular_min

end Arc

end SplitHeat
end Dual
end
end Landau.Sharp
