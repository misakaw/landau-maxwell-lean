module
public import Sharp.Ray28Travel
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

theorem action_change (E : Experiment d) (hd : 2 ≤ d) (hs : Standard μ)
    (hr : Rich μ) (ha : 0 ≤ a) (hn : 2 ≤ n)
    (hf : Running (prescribed μ) a b (source hn q) F) (z v : Space d)
    (ht : t ∈ Icc a b) :
    action μ z v t (F t) = action μ z v a (F a) +
      (change μ z v t (F t) 1 - change μ z v a (F a) 1) := by
  have he : (fun r => change μ z v t (F t) r - change μ z v a (F a) r) =
      fun r => r*(change μ z v t (F t) 1 - change μ z v a (F a) 1) :=
    funext fun r => affine_change E hd hs hr ha hn hf z v r ht
  have hh := (action_deriv E hd hs hr (ha.trans ht.1) z v (hf.1 t)).sub
    (action_deriv E hd hs hr ha z v (hf.1 a))
  have hb := ((hasDerivAt_id' (0:ℝ)).mul_const
    (change μ z v t (F t) 1 - change μ z v a (F a) 1))
  rw [← he,one_mul] at hb
  exact sub_eq_iff_eq_add'.mp (hh.unique hb)

theorem action_cont (hd : 2 ≤ d) (hs : Standard μ) (hr : Rich μ)
    (ha : 0 ≤ a) (hn : 2 ≤ n) (hf : Running (prescribed μ) a b (source hn q) F)
    (z v : Space d) :
    ContinuousOn (fun s => action μ z v s (F s)) (Icc a b) := by
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  exact (continuousOn_const.add
    ((change_cont hr ha hn hf z v 1).sub continuousOn_const)).congr
      (fun _ ht => action_change E hd hs hr ha hn hf z v ht)

theorem action_rate (hd : 2 ≤ d) (hs : Standard μ) (hr : Rich μ)
    (ha : 0 ≤ a) (hn : 2 ≤ n) (hf : Running (prescribed μ) a b (source hn q) F)
    (z v : Space d) (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => action μ z v s (F s)) (change μ z v t (quad (q t)) 1) t := by
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  apply (((change_rate hr ha hn hf z v 1 ht).sub_const (change μ z v a (F a) 1)).const_add
    (action μ z v a (F a))).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s h
  exact action_change E hd hs hr ha hn hf z v h

#print axioms action_cont
#print axioms action_rate

end Ray

end Dual

end
end Landau.Sharp
