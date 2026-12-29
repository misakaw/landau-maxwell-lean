module
public import Sharp.Vista29Clock
public import Sharp.SplitHeat29FlameFloor
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Vista
variable {d : ℕ}

open Dual.SplitHeat.Rectangle Dual.SplitHeat.BeamModel Landau.Dynamics Landau.Velocity.Walk
variable {t j a b δ : ℝ}

theorem physical_width (hd : 2 ≤ d) (t : ℝ) :
    Chord.driftWidth d t =
      (damp 1 t-damp (2+2*beta d) t)/(1+2*beta d) := by
  have he : thermalFactor d t = damp (2+2*beta d) t := by
    rw [thermalFactor,speed hd,damp]
    congr 1
    ring
  rw [Chord.driftWidth_eq,he,show damp 1 t = Real.exp (-2*t) by simp [damp] ]
  rw [beta,mul_one_div]

theorem width_low (hd : 2 ≤ d) (t : ℝ) :
    scale t*damp (1+2*beta d) t ≤ Chord.driftWidth d t := by
  let k := beta d
  have hj : 0 < k := j_pos hd
  have he : Real.exp (4*k*t)*damp (1+2*k) t = damp 1 t := by
    rw [damp,← Real.exp_add,damp]
    congr 1
    ring
  have hx : scale t ≤ 2*t := by
    unfold scale
    linarith only [Real.add_one_le_exp (-2*t)]
  have hy : 1+2*k*scale t ≤ Real.exp (4*k*t) :=
    le_trans (by linarith only [mul_le_mul_of_nonneg_left hx hj.le])
      (Real.add_one_le_exp (4*k*t))
  have hz := mul_le_mul_of_nonneg_right hy (damp_pos (1+2*k) t).le
  rw [he] at hz
  have hρ : damp (2+2*k) t = (1-scale t)*damp (1+2*k) t := by
    rw [← damp_one,damp_add,show 1+(1+2*k)=2+2*k by ring]
  rw [physical_width hd,le_div_iff₀ (show 0 < 1+2*k by positivity),hρ]
  change scale t*damp (1+2*k) t*(1+2*k) ≤ _
  linarith only [hz]

theorem width_caps (hd : 4 ≤ d) (ht : 0 < t) (hy : scale t ≤ 1/10)
    (hδ : 0 ≤ δ) :
    Chord.driftWidth d t ∈ Icc (0:ℝ) (scale t) ∧
    (1+beta d)*scale t^2*(1-scale t/4) ≤ bandClock d δ t := by
  have h := Dual.SplitHeat.Flame.variance_floor hd ht hy
  have hj := (small hd).1
  have hh : 0 ≤ 1-scale t/4 := by linarith only [hy]
  have hx := positive ht
  have hw : 0 ≤ Chord.driftWidth d t :=
    (mul_nonneg hx.le (damp_pos _ _).le).trans (width_low (d:=d) (by omega) t)
  rw [Chord.band_expansion,zero_mul,add_zero] at h
  constructor
  · exact ⟨hw,sub_le_self _ ((show 0 ≤ (1+beta d)*scale t^2*(1-scale t/4)
      by positivity).trans h)⟩
  rw [Chord.band_expansion]
  exact h.trans (le_add_of_nonneg_right (mul_nonneg hδ hw))

#print axioms width_low
#print axioms width_caps

end Vista
end
end Landau.Sharp
