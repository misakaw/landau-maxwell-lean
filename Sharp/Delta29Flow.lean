module
public import Sharp.Delta29Rat
public import Sharp.Rill29Frame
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

include hξ

theorem d_time : HasDerivAt time (1/(2*(1-ξ))) ξ := by
  convert (((((hasDerivAt_id' ξ).const_sub 1).log (sub_pos.mpr hξ.2).ne').neg).div_const 2) using 1
  · rfl
  have hp := sub_pos.mpr hξ.2
  field_simp

include hd
theorem d_width : deriv (Intrinsic.width d) ξ = cutoff d (Intrinsic.width d ξ)/(1-ξ) := by
  have hb : 0 < cutoff d (Intrinsic.width d ξ) := B_pos hd ξ 0 id id
  have hf := (Rill.dtime hd hb).comp ξ (Rill.width_dot hξ d)
  rw [show rewind d ∘ Intrinsic.width d = time by exact funext (Rill.timed hd)] at hf
  have he := hf.unique (d_time hξ)
  rw [Rill.β] at he
  have hp := sub_pos.mpr hξ.2
  field_simp at he ⊢
  exact he

omit hd hξ in
theorem speed (d : ℕ) (ξ : ℝ) : Intrinsic.speed d ξ 1 = 1/cutoff d (Intrinsic.width d ξ) := by
  rw [Rill.speed_eq, one_mul, Rill.β, one_div]

theorem d_speed :
    (frame d l ξ 1).u = (1-beta d)/(cutoff d (Intrinsic.width d ξ)*(1-ξ)) := by
  have hb : 0 < cutoff d (Intrinsic.width d ξ) := B_pos hd ξ 0 id id
  have hf := (Rill.dβ hb).comp ξ (Rill.width_dot hξ d)
  have ht : (fun u => Intrinsic.speed d u 1) = Rill.β d ∘ Intrinsic.width d := by
    funext u
    simp only [Rill.speed_eq,one_mul,Function.comp_apply]
  have hh := Rill.speed_dot hd hξ (show (1:ℝ) ∈ Icc 0 1 from right_mem_Icc.mpr zero_le_one)
  rw [ht] at hh
  rw [frame,hh.unique hf,d_width hd hξ,Rill.β]
  have hp := sub_pos.mpr hξ.2
  field_simp

include h hl

theorem ClockData.d_N (ha : l ∈ Icc (0:ℝ) 1)
    (hz : DifferentiableAt ℝ Z (Intrinsic.width d ξ))
    (hc : DifferentiableAt ℝ C (Intrinsic.width d ξ)) :
    let m := actual d v Z C ξ
    (frame d l ξ 1).n = m.NJ / m.J^2 * (m.B / m.u) := by
  have a := jets (beta d) v hz hc
  have hr := (a.den.div a.cold (h.J_pos hd hξ hl ha).ne').comp ξ (Rill.width_dot hξ d)
  have hh := Rill.norm_dot hd ha hξ
  have hf := hh.unique (hr.congr_of_eventuallyEq (by
    filter_upwards [Ioo_mem_nhds hξ.1 hξ.2] with x hx
    exact h.N_eq hd hx hl ha))
  dsimp only
  rw [frame,hf,d_width hd hξ,h.u_eq hξ,B]
  rfl

theorem ClockData.d_m (ha : l ∈ Icc (0:ℝ) 1)
    (hz : DifferentiableAt ℝ Z (Intrinsic.width d ξ))
    (hc : DifferentiableAt ℝ C (Intrinsic.width d ξ)) :
    let m := actual d v Z C ξ
    (frame d l ξ 1).h = m.CJ / m.J^2 * (m.B / m.u) := by
  have a := jets (beta d) v hz hc
  have hr := (a.main.div a.cold (h.J_pos hd hξ hl ha).ne').comp ξ (Rill.width_dot hξ d)
  have hh := Rill.hot_dot hd ha hξ (show (1:ℝ) ∈ Icc 0 1 from right_mem_Icc.mpr zero_le_one)
  have hf := hh.unique (hr.congr_of_eventuallyEq (by
    filter_upwards [Ioo_mem_nhds hξ.1 hξ.2] with x hx
    exact h.m_eq hd hx hl ha))
  dsimp only
  rw [frame,hf,d_width hd hξ,h.u_eq hξ,B]
  rfl

#print axioms ClockData.d_m
#print axioms ClockData.d_N

end Delta
end
end Landau.Sharp
