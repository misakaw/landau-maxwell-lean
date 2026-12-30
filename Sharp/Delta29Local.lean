module
public import Sharp.Delta29Relations
public import Sharp.Facet29Box
public import Sharp.Facet29Join
public import Sharp.Facet29Clock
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

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open BeamModel (beta)
open Vista (Strip clock damp normFactor)
open Crate (radius)
variable {q : ℕ} {T t δ v j ξ : ℝ}

open Rill (frame)
open Facet (Bounds)
open Sill (Frame)
variable {Z C : ℝ → ℝ}

def At (j : ℝ) (Z C : ℝ → ℝ) (s : ℝ) : Prop :=
  DifferentiableAt ℝ Z s ∧ DifferentiableAt ℝ C s ∧
  Bounds j s (Z s) (deriv Z s) (C s) (deriv C s)

theorem ratio (hu : Strip d T δ v) :
    δ/scale T = (1+beta d)*v ∧ δ/scale T ∈ Ioc (0:ℝ) 1 := by
  have ht := Rectangle.positive hu.time
  refine ⟨(div_eq_iff ht.ne').mpr ?_,div_pos hu.range.1 ht,(div_le_one ht).mpr hu.range.2⟩
  rw [hu.value]
  ring

theorem linked (hu : Strip d T δ v) (hξ : ξ ∈ Ioc 0 (scale T)) (h : ClockData d Z C)
    (ha : At (beta d) Z C (Intrinsic.width d ξ)) :
    Relations (frame d (δ/scale T) ξ 1) (actual d v Z C ξ) := by
  have hi : ξ ∈ Ioo (0:ℝ) 1 := ⟨hξ.1,hξ.2.trans_lt (Hinge.scale_valid hu.time).2⟩
  obtain ⟨he,hv⟩ := ratio hu
  exact h.connect hu.dim hi he hv (hξ.2.trans hu.short) ha.1 ha.2.1

theorem controlled (hu : Strip d T δ v) (hξ : ξ ∈ Ioc 0 (scale T))
    (hj : Facet.Checked) (ha : At (beta d) Z C (Intrinsic.width d ξ))
    {f : Frame} (hf : Relations f (actual d v Z C ξ)) :
    Market.Within (Facet.params (actual d v Z C ξ)) (6*beta d-1) := by
  have hb := Ioc_subset_Icc_self (Rectangle.small hu.dim)
  obtain ⟨hs,hv,t,ht,he⟩ := Facet.rectangle hu hξ
  refine Facet.boxes hj hb ht hv ?_ hf.u_pos hf.J_pos hf.B_pos hf.C_pos hf.center
  exact Facet.matching hb (Ioc_subset_Icc_self hs) hv he ha.2.2

#print axioms linked
#print axioms controlled

end Delta
end
end Landau.Sharp
