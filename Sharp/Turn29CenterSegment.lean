module
public import Sharp.Turn29CenterStep
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Turn

namespace Center
open Landau.Sharp.Dual.Turn.Frame
variable {d n : ℕ} {x z M p : Space d} {f : Scalar d} {i j k : Fin d}
  {ν : Curve d} {t s a b T r P : ℝ}

open SplitHeat
variable [NeZero d] {ι : Type*} [Fintype ι] {B : Cloud ι d} {G : Profile}
    {A : Scheme d} {K : ι → Fin d → Fin d → ℝ → ℝ} {C P' : ℝ → ℝ}

structure Account (G : Profile) (A : Scheme d) (B : Cloud ι d) (k : Fin d) (T : ℝ)
    (P : ℝ → ℝ) (C : ℝ → ℝ) : Prop where
  initial : G.toGauge.start (A.p 0) B.start k ≤ C 0
  cont : ContinuousOn C (Icc 0 T)
  cover : ∀ t ∈ Ioc 0 T, ∃ r, HasDerivAt C r t ∧
    (∑ i, B.p i * fareAt G A B i k (P t) t) ≤ r

theorem segment {P : ℝ → ℝ} (h : G.Valid A T) (hv : Ready A k T) (hs : Standard B.start)
    (hr : Rich B.start) (hm : A.M = prescribed B.start)
    (hx : ∀ i, Trace A (tagFlow B i) k T (K i))
    (hk : ∀ i, Velocity.diagonal B.start i ≤ Velocity.diagonal B.start k)
    (hF : Factors d) (hP : ∀ t ∈ Ioc 0 T, ∀ l, A.p t l ≤ P t)
    (hc : Account G A B k T P C) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hn : 2 ≤ n) (F : ι → ℝ → Scalar d)
    (hf : ∀ i, Running A.M a b (source hn A.q) (F i)) :
    G.total A B k C a (fun i => F i a) ≤ G.total A B k C b (fun i => F i b) := by
  apply Scheme.rise (f:=fun t => G.total A B k C t (fun i => F i t)) hab
  · apply (hc.cont.mono (Icc_subset_Icc ha hb)).add
    exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
      (Profile.along_cont h hv hs hr hm (z:=B.z i) (Shift.off k (B.z i)) (hx i) ha hb hn (hf i))
  intro t ht
  have ht' : t ∈ Ioc 0 T := ⟨ha.trans_lt ht.1,ht.2.le.trans hb⟩
  obtain ⟨r,hr',he⟩ := hc.cover t ht'
  have hj (i : ι) := step h hv hs hr hm i (hx i) hk hF (hP t ht') ha hb hn (hf i) ht
  refine ⟨_,hr'.add (HasDerivAt.fun_sum (u:=Finset.univ)
    (fun i _ => (hj i).1.const_mul (B.p i))),?_⟩
  have hi := Finset.sum_nonneg (s:=Finset.univ) fun i _ =>
    mul_nonneg (B.positive i).le (hj i).2
  simp only [mul_add,Finset.sum_add_distrib] at hi he
  linarith only [hi,he]

theorem polynomial {P : ℝ → ℝ} (h : G.Valid A T) (hv : Ready A k T) (hs : Standard B.start)
    (hr : Rich B.start) (hm : A.M = prescribed B.start)
    (hx : ∀ i, Trace A (tagFlow B i) k T (K i))
    (hk : ∀ i, Velocity.diagonal B.start i ≤ Velocity.diagonal B.start k)
    (hF : Factors d) (hP : ∀ t ∈ Ioc 0 T, ∀ l, A.p t l ≤ P t)
    (hc : Account G A B k T P C) (ht : 0 ≤ T) (f : ι → Scalar d)
    (hf : ∀ i, Poly n (f i)) :
    0 ≤ G.total A B k C T f := by
  have hn : 2 ≤ max 2 n := le_max_left _ _
  refine propagate (Q:=source hn A.q) (source_cont hn hv.valid.continuous_q) ht
    hv.valid.continuous_M (fun t g => 0 ≤ G.total A B k C t g) ?_ ?_ f
    (fun i => (hf i).mono (le_max_right _ _))
  · exact fun g hg => Profile.total_zero h hv.valid ht B hc.initial g hg
  exact fun _ _ ha hab hb F hg hu =>
    hu.trans (segment h hv hs hr hm hx hk hF hP hc ha hab hb hn F hg)

#print axioms polynomial

end Center
end Turn
end Dual
end
end Landau.Sharp
