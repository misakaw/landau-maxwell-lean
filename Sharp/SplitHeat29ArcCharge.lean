module
public import Sharp.SplitHeat29ArcBound
public import Sharp.Spread29Continue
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
open Landau.Sharp.Digits.Vector

theorem early (hd : 4 ≤ d) (ht : 0 < t)
    (hs : scale t ∈ Icc (1/2:ℝ) (5/8)) :
    major d 0 t (19/20) ≤ 19/20+(19/20)^2/(d:ℝ)+(7/20-5/2*(scale t-1/2)) := by
  apply bound hd ht ⟨le_rfl,zero_le_one⟩
  intro z hz
  rw [sub_zero,show 7/20-5/2*(scale t-1/2) = (7-50*(scale t-1/2))/20 by ring]
  exact Tight.early hs (Ioc_subset_Icc_self (small hd)) hz

theorem middle (hd : 4 ≤ d) (ht : 0 < t)
    (hs : scale t ∈ Icc (2/5:ℝ) (5/8)) :
    major d (1/8) t (19/20) ≤ 19/20+(19/20)^2/(d:ℝ)+(7/25-8/5*(scale t-2/5)) := by
  apply bound hd ht (by norm_num)
  intro z hz
  rw [show (1:ℝ)-1/8 = 7/8 by norm_num,
    show 7/25-8/5*(scale t-2/5) = (7-40*(scale t-2/5))/25 by ring]
  exact Tight.middle hs (Ioc_subset_Icc_self (small hd)) hz

theorem outer (hd : 4 ≤ d) (ht : 0 < t)
    (hs : scale t ∈ Icc (1/3:ℝ) (4/5)) :
    major d (1/4) t 1 ≤ 1+1^2/(d:ℝ)+0 := by
  apply bound hd ht (by norm_num)
  intro z hz
  rw [show (1:ℝ)-1/4 = 3/4 by norm_num]
  exact Tight.outer hs (Ioc_subset_Icc_self (small hd)) hz

theorem top (hd : 4 ≤ d) (ht : 0 < t)
    (hs : scale t ∈ Icc (5/8:ℝ) (4/5)) :
    major d 0 t 1 ≤ 1+1^2/(d:ℝ)+0 := by
  apply bound hd ht ⟨le_rfl,zero_le_one⟩
  intro z hz
  rw [sub_zero]
  exact Tight.top hs (Ioc_subset_Icc_self (small hd)) hz

theorem crossing (hv : MomentFlow ν) {b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hi : ScaledD ν a ≤ (d:ℝ)+1)
    (hc : ∀ x ∈ Icc a b, ∀ n,
      Regular (flowLog ν (regR n) (regS n) x) →
      (d:ℝ)+1 ≤ sliceValue ν n x →
        sliceCost ν n x ≤ 1+1^2/(d:ℝ)+0) :
    ScaledD ν b ≤ (d:ℝ)+1 := by
  apply spread29_flow hv hv.dim ha hab zero_le_one hi (fun _ => 0) (fun _ => 0)
  · apply ContDiffOn.absolutelyContinuousOnInterval
    exact contDiffOn_const
  · exact Eventually.of_forall fun x _ => by simp
  · exact fun _ _ => le_rfl
  · rfl
  · simp
  exact hc

#print axioms early
#print axioms middle
#print axioms outer
#print axioms top
#print axioms crossing

end Arc

end SplitHeat
end Dual
end
end Landau.Sharp
