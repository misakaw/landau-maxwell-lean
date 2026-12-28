module
public import Sharp.Ray28Path
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

open Landau.Velocity.Walk

namespace Ray

variable [NeZero d] {F : ℝ → Scalar d} {q : ℝ → Space d}

theorem change_cont (hr : Rich μ) (ha : 0 ≤ a) (hn : 2 ≤ n)
    (hf : Running (prescribed μ) a b (source hn q) F) (z v : Space d) (r : ℝ) :
    ContinuousOn (fun t => change μ z v t (F t) r) (Icc a b) := by
  have hh (x : Space d) : ContinuousOn (fun t => expect μ x t (F t)) (Icc a b) :=
    fun t ht => (hf.2 t ht).mean_cont (hr.law x) (fun _ hs => ha.trans hs.1) ht
  exact ((hh _).sub (hh _)).div_const 2

theorem change_rate (hr : Rich μ) (ha : 0 ≤ a) (hn : 2 ≤ n)
    (hf : Running (prescribed μ) a b (source hn q) F) (z v : Space d) (r : ℝ)
    (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => change μ z v s (F s) r) (change μ z v t (quad (q t)) r) t := by
  have hu := Ioo_subset_Icc_self ht
  have hg : Change (prescribed μ t) (Icc a b) t F (quad (q t)) := by
    refine ⟨_,hf.2 t hu,fun x => ?_⟩
    change (-Velocity.backward (prescribed μ t) (F t) x + quad (q t) x) +
      Velocity.backward (prescribed μ t) (F t) x = _
    ring
  have hh (x : Space d) :
      HasDerivAt (fun s => expect μ x s (F s)) (expect μ x t (quad (q t))) t :=
    (hg.integrate (hr.law x) (fun _ hs => ha.trans hs.1) hu (ha.trans_lt ht.1)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  exact ((hh _).sub (hh _)).div_const 2

theorem affine_change (E : Experiment d) (hd : 2 ≤ d) (hs : Standard μ)
    (hr : Rich μ) (ha : 0 ≤ a) (hn : 2 ≤ n)
    (hf : Running (prescribed μ) a b (source hn q) F) (z v : Space d) (r : ℝ)
    (ht : t ∈ Icc a b) :
    change μ z v t (F t) r - change μ z v a (F a) r =
      r*(change μ z v t (F t) 1 - change μ z v a (F a) 1) := by
  let G := fun s => change μ z v s (F s) r - r*change μ z v s (F s) 1
  have hc : ContinuousOn G (Icc a t) :=
    ((change_cont hr ha hn hf z v r).sub
      (continuousOn_const.mul (change_cont hr ha hn hf z v 1))).mono
        (Icc_subset_Icc_right ht.2)
  have hh (s : ℝ) (h : s ∈ Ioo a t) : HasDerivAt G 0 s := by
    have hh := fun r => change_rate hr ha hn hf z v r (Ioo_subset_Ioo_right ht.2 h)
    apply ((hh r).sub ((hh 1).const_mul r)).congr_deriv
    exact sub_eq_zero.mpr (linear_quad E hd hs hr (ha.trans_lt h.1) z v (q s) r)
  have h₁ : G a ≤ G t := Scheme.rise ht.1 hc (fun s h => ⟨_,hh s h,le_rfl⟩)
  have h₂ : -G a ≤ -G t := Scheme.rise (f:=fun u => -G u) ht.1 hc.neg
    (fun s h => ⟨_,(hh s h).neg,by simp⟩)
  unfold G at h₁ h₂
  linarith only [h₁,h₂]

#print axioms affine_change

end Ray

end Dual

end
end Landau.Sharp
