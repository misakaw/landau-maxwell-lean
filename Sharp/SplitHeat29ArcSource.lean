module
public import Sharp.SplitHeat29ArcCharge
public import Sharp.Tight29SliceCost
public import Sharp.Spread29Profiles
public import Sharp.FastLate28Actual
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
variable {δ b : ℝ}

theorem actual (hd : 4 ≤ d) (hv : MomentFlow ν) (ht : 0 < t) (n : ℕ)
    (hr : Regular (flowLog ν (regR n) (regS n) t)) (hδ : MinDiffusion (ν 0) δ)
    (hk : k ∈ Icc (0:ℝ) 1) (hh : (d:ℝ)+k ≤ sliceValue ν n t) :
    sliceCost ν n t ≤ major d δ t k := by
  have h := tight29_sliceCost_bound hd hv ht n hr hk.1 hk.2 hh (info_bound hv ht n hr hδ)
  unfold major
  dsimp only
  refine h.trans_eq ?_
  ring

theorem uniform (hv : MomentFlow ν) : MinDiffusion (ν 0) 0 :=
  ⟨le_rfl,zero_le_one,(hv.normal 0 le_rfl).diffusivity_nonneg hv.dim⟩

theorem first (hd : 4 ≤ d) (hv : MomentFlow ν)
    (ha : 0 < a) (hab : a ≤ b) (hs : scale a = 1/2) (ht : scale b ≤ 5/8)
    (hi : ScaledD ν a ≤ (d:ℝ)+19/20) : ScaledD ν b ≤ (d:ℝ)+1 := by
  refine spread29_first hv hv.dim ha hab hs ht hi ?_
  intro x hx n hr hh
  have h := ha.trans_le hx.1
  refine (actual hd hv h n hr (uniform hv) (by norm_num) hh).trans (early hd h ?_)
  exact ⟨hs.ge.trans (scale_order.mpr hx.1),(scale_order.mpr hx.2).trans ht⟩

theorem second (hd : 4 ≤ d) (hv : MomentFlow ν)
    (ha : 0 < a) (hab : a ≤ b) (hs : scale a = 2/5) (ht : scale b ≤ 5/8)
    (hδ : MinDiffusion (ν 0) (1/8))
    (hi : ScaledD ν a ≤ (d:ℝ)+19/20) : ScaledD ν b ≤ (d:ℝ)+1 := by
  refine spread29_second hv hv.dim ha hab hs ht hi ?_
  intro x hx n hr hh
  have h := ha.trans_le hx.1
  refine (actual hd hv h n hr hδ (by norm_num) hh).trans (middle hd h ?_)
  exact ⟨hs.ge.trans (scale_order.mpr hx.1),(scale_order.mpr hx.2).trans ht⟩

theorem after_third (hd : 4 ≤ d) (hv : MomentFlow ν)
    (ha : 0 < a) (hab : a ≤ b) (hs : 1/3 ≤ scale a) (ht : scale b ≤ 4/5)
    (hδ : MinDiffusion (ν 0) (1/4))
    (hi : ScaledD ν a ≤ (d:ℝ)+1) : ScaledD ν b ≤ (d:ℝ)+1 := by
  refine crossing hv ha hab hi ?_
  intro x hx n hr hh
  have h := ha.trans_le hx.1
  refine (actual hd hv h n hr hδ (by norm_num) hh).trans (outer hd h ?_)
  exact ⟨hs.trans (scale_order.mpr hx.1),(scale_order.mpr hx.2).trans ht⟩

theorem final_leg (hd : 4 ≤ d) (hv : MomentFlow ν)
    (ha : 0 < a) (hab : a ≤ b) (hs : 5/8 ≤ scale a) (ht : scale b ≤ 4/5)
    (hi : ScaledD ν a ≤ (d:ℝ)+1) : ScaledD ν b ≤ (d:ℝ)+1 := by
  refine crossing hv ha hab hi ?_
  intro x hx n hr hh
  have h := ha.trans_le hx.1
  refine (actual hd hv h n hr (uniform hv) (by norm_num) hh).trans (top hd h ?_)
  exact ⟨hs.trans (scale_order.mpr hx.1),(scale_order.mpr hx.2).trans ht⟩

#print axioms first
#print axioms second
#print axioms after_third
#print axioms final_leg

end Arc

end SplitHeat
end Dual
end
end Landau.Sharp
