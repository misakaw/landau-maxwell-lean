module
public import Sharp.Delta29Basic
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Delta
variable {d : ℕ}

open Facet (Datum exactData params)
open Dual.SplitHeat.BeamModel (beta)
open Sill (Frame)
variable {j v s t ξ : ℝ} {Z C : ℝ → ℝ}

open Dual.SplitHeat
open Landau.Dynamics Landau.Velocity.Walk
open Vista (damp clock)
open Arch (time cutoff rewind)
open Intrinsic (baseVar)
variable {l : ℝ}

open Rill (frame Y G R)
variable (h : ClockData d Z C) (hd : 4 ≤ d) (hξ : ξ ∈ Ioo (0:ℝ) 1)
  (hl : l = (1+beta d)*v)

include hd hξ
theorem G_at : G d (Intrinsic.width d ξ) = (Y d (Intrinsic.width d ξ))^2*ξ := by
  rw [Rill.travel,Rill.timed hd,Arch.scale_time hξ.2]

omit hξ in
theorem R_at (ξ : ℝ) : R d (Intrinsic.width d ξ) =
    (Y d (Intrinsic.width d ξ))^2*Chord.driftWidth d (time ξ) := by
  rw [Rill.drift hd,Rill.timed hd]

include h hl
theorem ClockData.var_eq : baseVar d l ξ =
    (Y d (Intrinsic.width d ξ))^2 * (1+beta d) * (actual d v Z C ξ).J := by
  have he := Rill.calibration hd hξ l
  rw [G_at hd hξ,R_at hd] at he
  apply mul_right_cancel₀ (Intrinsic.width_pos hd hξ).ne'
  rw [he,Datum.J,B]
  linear_combination
    -(cutoff d (Intrinsic.width d ξ)*(Y d (Intrinsic.width d ξ))^2) * (h.A_eq hξ hl)

theorem ClockData.J_pos (ha : l ∈ Icc (0:ℝ) 1) : 0 < (actual d v Z C ξ).J := by
  have he := Intrinsic.baseVar_pos hd ha (Ioo_subset_Ico_self hξ)
  rw [h.var_eq hd hξ hl] at he
  have hj := (Rectangle.small hd).1
  exact pos_of_mul_pos_right he (by positivity)

theorem ClockData.m_eq (ha : l ∈ Icc (0:ℝ) 1) :
    Rill.hot d l ξ 1 = (actual d v Z C ξ).C / (actual d v Z C ξ).J := by
  have hv := Intrinsic.baseVar_pos hd ha (Ioo_subset_Ico_self hξ)
  have hs := Intrinsic.width_pos hd hξ
  have hp := h.J_pos hd hξ hl ha
  simp only [Rill.hot,one_mul,G_at hd hξ,R_at hd]
  rw [div_eq_div_iff (by positivity) hp.ne',h.var_eq hd hξ hl]
  linear_combination -((Y d (Intrinsic.width d ξ))^2*(actual d v Z C ξ).J) * (h.C_eq hξ hl)

theorem ClockData.N_eq (ha : l ∈ Icc (0:ℝ) 1) :
    Rill.N d l ξ = (actual d v Z C ξ).N / (actual d v Z C ξ).J := by
  have hv := Intrinsic.baseVar_pos hd ha (Ioo_subset_Ico_self hξ)
  have hp := h.J_pos hd hξ hl ha
  have he := Rill.y_damp d (Intrinsic.width d ξ)
  rw [Rill.timed hd,show (2:ℝ)=1+1 by norm_num,← Vista.damp_add,Vista.damp_one,
    Arch.scale_time hξ.2] at he
  rw [Rill.N,div_eq_div_iff hv.ne' hp.ne',Datum.N,h.F_eq hξ hl,h.u_eq hξ,
    h.var_eq hd hξ hl]
  linear_combination -((1+beta d)*Rill.A l ξ*(actual d v Z C ξ).J) * he

#print axioms ClockData.m_eq
#print axioms ClockData.N_eq

end Delta
end
end Landau.Sharp
