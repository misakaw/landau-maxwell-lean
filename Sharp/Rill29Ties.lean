module
public import Sharp.Rill29Frame
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Rill
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open BeamModel (beta)
open Vista (clock damp cap)
open Arch (rewind cutoff time)
open Intrinsic (width instant speed distance baseVar entries variation)
variable {ξ r S l : ℝ}

variable (hd : 4 ≤ d) (hl : l ∈ Icc (0:ℝ) 1) (hξ : ξ ∈ Ioo (0:ℝ) 1)
  (hr : r ∈ Icc (0:ℝ) 1)

open Sill (Frame Data Ties Aligned Moves Prepared)

include hd hξ hr
theorem profile_speed :
    (profile d (Intrinsic.width d ξ) r).B₁*deriv (Intrinsic.width d) ξ =
      dotX (speed d) ξ r := by
  have hv : 0 < cutoff d (r*Intrinsic.width d ξ) := valid hd hξ hr
  have h := (dprofileB hv).comp ξ (width_dot hξ d)
  exact h.deriv.symm

theorem profile_L :
    (profile d (Intrinsic.width d ξ) r).L₁*deriv (Intrinsic.width d) ξ =
      deriv (Intrinsic.width d) ξ * speed d ξ r+Intrinsic.width d ξ * dotX (speed d) ξ r := by
  have hv : 0 < cutoff d (r*Intrinsic.width d ξ) := valid hd hξ hr
  rw [linkL hv,← profile_speed hd hξ hr,speed_eq]
  ring

include hl
theorem gap_tangent :
    let f := frame d l ξ r
    let m := profile d (Intrinsic.width d ξ) r
    f.n*m.H+f.N*f.s*m.H₁ = f.u*f.b+f.B*f.l-f.s*f.m-f.S*f.h := by
  have hv : 0 < cutoff d (r*Intrinsic.width d ξ) := valid hd hξ hr
  have hW := (dwave hd (Intrinsic.width_pos hd hξ) hv).comp ξ (width_dot hξ d)
  have hD := (norm_dot hd hl hξ).mul hW
  have hE := ((speed_dot hd hξ hr).mul (cold_dot hd hl hξ hr)).sub
    ((width_dot hξ d).mul (hot_dot hd hl hξ hr))
  have he : (N d l * ((fun u => wave d u r) ∘ Intrinsic.width d)) =ᶠ[𝓝 ξ]
      ((fun u => speed d u r) * (fun u => cold d l u r) -
        Intrinsic.width d * (fun u => hot d l u r)) := by
    filter_upwards [Ioo_mem_nhds hξ.1 hξ.2] with u hu
    exact relation hd hl hu hr
  have ht := hD.unique (hE.congr_of_eventuallyEq he)
  simp only [Function.comp_apply] at ht
  simp only [frame,profile]
  linear_combination ht

theorem ties :
    Ties (profile d (Intrinsic.width d ξ) r) (frame d l ξ r) :=
  ⟨rfl,rfl,profile_speed hd hξ hr,rfl,profile_L hd hξ hr,
    relation hd hl hξ hr,gap_tangent hd hl hξ hr⟩

theorem aligned :
    Aligned (entries d l ξ r 0) (variation d l ξ r 0) (frame d l ξ r) := by
  have hv := Intrinsic.entries_deriv hd hl
    (Intrinsic.zero_valid (Ioo_subset_Ico_self hξ) hr) hξ.1
  refine ⟨Intrinsic.outHot_at hd (Ioo_subset_Ico_self hξ) hr,rfl,?_,?_⟩
  · apply (hv .hot).unique
    apply (speed_dot hd hξ hr).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hξ.1 hξ.2] with u hu
    exact Intrinsic.outHot_at hd (Ioo_subset_Ico_self hu) hr
  exact (hv .width).unique (width_dot hξ d)

#print axioms ties
#print axioms aligned

end Rill
end
end Landau.Sharp
