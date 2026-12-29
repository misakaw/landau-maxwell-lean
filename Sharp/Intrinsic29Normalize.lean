module
public import Sharp.Intrinsic29Lapse
public import Mathlib.Tactic.LinearCombination
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Intrinsic
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Vista (clock damp cap normFactor chartUnit price Strip)
variable {T t r s u v ξ δ : ℝ} {i : ℕ} {g : Grid T}
open Arch (fraction time cutoff rewind gap clock_pos)
variable {G : ℕ → Grid T} {a : ℕ → ℝ} {h j θ : ℝ}
variable {l : ℝ}
def ratio (d : ℕ) (ξ : ℝ) := offset d ξ 1 * exprel (-2*time ξ)

def driftRatio (d : ℕ) (ξ : ℝ) :=
  damp 1 (time ξ) * offset d ξ 1 * exprel (-2*(1+2*beta d)*time ξ)

/-- Square of the physical normalization at positive width, extended
through zero before any limit is taken. Here l is δ/scale(T). -/
def baseVar (d : ℕ) (l ξ : ℝ) :=
  (ratio d ξ + beta d*(1-l*ξ)*driftRatio d ξ)/damp (1+beta d) (time ξ)

@[simp] theorem ratio_zero (d : ℕ) : ratio d 0 = 1 := by simp [ratio]
@[simp] theorem driftRatio_zero (d : ℕ) : driftRatio d 0 = 1 := by simp [driftRatio,damp]
@[simp] theorem baseVar_zero (d : ℕ) (l : ℝ) : baseVar d l 0 = 1+beta d := by
  simp [baseVar,damp]

theorem offset_one (hd : 4 ≤ d) (ξ : ℝ) :
    width d ξ*offset d ξ 1 = 2*time ξ := by rw [← instant_eq hd,instant_one hd]

theorem ratio_eq (hd : 4 ≤ d) (hξ : ξ < 1) :
    width d ξ*ratio d ξ = ξ := by
  rw [ratio,← mul_assoc,offset_one hd]
  have he := exp_sub (-2*time ξ)
  have hs := Arch.scale_time hξ
  unfold scale at hs
  linarith only [he,hs]

theorem driftRatio_eq (hd : 4 ≤ d) (ξ : ℝ) :
    width d ξ * driftRatio d ξ = Chord.driftWidth d (time ξ) := by
  have hp : 0 < 1+2*beta d := by have := (Rectangle.small hd).1; positivity
  have he : damp (2+2*beta d) (time ξ) =
      damp 1 (time ξ)*damp (1+2*beta d) (time ξ) := by
    rw [Vista.damp_add,show 1+(1+2*beta d) = 2+2*beta d by ring]
  rw [Vista.physical_width (d:=d) (by omega),he,eq_div_iff hp.ne',driftRatio]
  have hu := exp_sub (-2*(1+2*beta d)*time ξ)
  change -2*(1+2*beta d)*time ξ*_ = damp (1+2*beta d) (time ξ)-1 at hu
  calc
    _ = -damp 1 (time ξ)*(-2*(1+2*beta d)*time ξ*
          exprel (-2*(1+2*beta d)*time ξ)) := by
      linear_combination damp 1 (time ξ) * exprel (-2*(1+2*beta d)*time ξ) *
        (1+2*beta d) * (offset_one hd ξ)
    _ = _ := by rw [hu];ring

theorem baseVar_eq (hd : 4 ≤ d) (hξ : ξ ∈ Ioo (0:ℝ) 1) (l : ℝ) :
    baseVar d l ξ = cap d (l*ξ) (time ξ)/(width d ξ*damp (1+beta d) (time ξ)) := by
  have hw := width_pos hd hξ
  have hp := Vista.damp_pos (1+beta d) (time ξ)
  rw [baseVar,cap,Arch.scale_time hξ.2,← driftRatio_eq hd]
  field_simp
  linarith only [ratio_eq hd hξ.2]

theorem baseVar_pos (hd : 4 ≤ d) (hl : l ∈ Icc (0:ℝ) 1)
    (hξ : ξ ∈ Ico (0:ℝ) 1) : 0 < baseVar d l ξ := by
  rcases hξ.1.eq_or_lt with he|hp
  · rw [← he,baseVar_zero]
    exact add_pos zero_lt_one (Rectangle.small hd).1
  have hx : ξ ∈ Ioo (0:ℝ) 1 := ⟨hp,hξ.2⟩
  have ha : l*ξ ∈ Icc 0 (scale (time ξ)) := by
    rw [Arch.scale_time hξ.2]
    exact ⟨mul_nonneg hl.1 hp.le,mul_le_of_le_one_left hp.le hl.2⟩
  have h₀ := Vista.cap_lower hd (Arch.time_pos hx) ha
  have hm := Vista.damp_pos (1+beta d) (time ξ)
  have ht := Rectangle.positive (Arch.time_pos hx)
  have hj := (Rectangle.small hd).1
  rw [baseVar_eq hd hx]
  exact div_pos (lt_of_lt_of_le (by positivity) h₀) (mul_pos (width_pos hd hx) hm)

theorem base_unit (hd : 4 ≤ d) (hξ : ξ ∈ Ioo (0:ℝ) 1) (l : ℝ) :
    Real.sqrt (baseVar d l ξ) = normFactor d (l*ξ) (time ξ) := by
  rw [baseVar_eq hd hξ]
  rfl

#print axioms driftRatio_eq
#print axioms baseVar_eq
#print axioms baseVar_pos

end Intrinsic
end
end Landau.Sharp
