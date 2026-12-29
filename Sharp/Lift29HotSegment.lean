module
public import Sharp.Lift29HotStep
public import Sharp.Lift29HotMany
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

namespace SplitHeat
namespace Hot
open Turn
variable {d n m : ℕ} {x z M p : Space d} {f g : Scalar d} {i j k : Fin d}
  {ν : Curve d} {μ : Measure (Space d)} {t s a b T r P l c v u : ℝ}

open Turn.Center

variable [NeZero d] {ι : Type*} [Fintype ι] {B : Cloud ι d} {G : Profile}
    {A : Scheme d} {K : ι → Fin d → Fin d → ℝ → ℝ} {C L : ℝ → ℝ}
    {R : ι → Path d}

def total (G : Profile) (A : Scheme d) (B : Cloud ι d) (k : Fin d)
    (C : ℝ → ℝ) (R : ι → Path d) (s : ℝ) (f : ι → Scalar d) :=
  C s + ∑ i, B.p i * amount G A (tagFlow B i) k (R i) s (f i)

theorem origin (h : G.Valid A T) (h₀ : G.κ = 0) (hv : A.Valid T)
    (ht : 0 ≤ T) (hr : ∀ i, (R i).Valid A (tagFlow B i) k T L)
    (hc : G.toGauge.start (A.p 0) B.start k ≤ C 0) (f : ι → Scalar d)
    (hf : ∀ i, Poly n (f i)) :
    0 ≤ total G A B k C R 0 f := by
  have he := Profile.total_zero h hv ht B hc f hf
  have hh (i : ι) :
      amount G A (tagFlow B i) k (R i) 0 (f i) =
      G.value A B.start (B.z i) (Shift.off k (B.z i)) k 0 (f i) := by
    simp only [amount,(hr i).eqn.start,(hr i).init,LinearMap.zero_apply,mul_zero,sub_zero,
      add_zero,Profile.value,h₀,zero_mul]
    rfl
  simpa only [total,hh,Profile.total] using he

theorem segment {P : ℝ → ℝ} (h : G.Valid A T) (h₀ : G.κ = 0) (hv : Ready A k T) (hs : Standard B.start)
    (hr : Rich B.start) (hm : A.M = prescribed B.start)
    (hx : ∀ i, Trace A (tagFlow B i) k T (K i))
    (hk : ∀ i, Velocity.diagonal B.start i ≤ Velocity.diagonal B.start k)
    (hL : Prices A k T L) (hp : ∀ i, (R i).Valid A (tagFlow B i) k T L)
    (hP : ∀ t ∈ Ioc 0 T, ∀ l, A.p t l ≤ P t)
    (hc : Cooling.Account G A B k T P C) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hn : 2 ≤ n) (F : ι → ℝ → Scalar d)
    (hf : ∀ i, Running A.M a b (input hn A k (R i)) (F i)) :
    total G A B k C R a (fun i => F i a) ≤ total G A B k C R b (fun i => F i b) := by
  apply Scheme.rise (f:=fun t => total G A B k C R t (fun i => F i t)) hab
  · apply (hc.cont.mono (Icc_subset_Icc ha hb)).add
    exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
      (amount_cont h hv (hx i) (hp i) ha hb (hf i))
  intro t ht
  have ht' : t ∈ Ioc 0 T := ⟨ha.trans_lt ht.1,ht.2.le.trans hb⟩
  obtain ⟨r,hr',he⟩ := hc.cover t ht'
  have hj (i : ι) := step h h₀ hv hs hr hm i (hx i) hk (hP t ht') hL (hp i) ha hb (hf i) ht
  refine ⟨_,hr'.add (HasDerivAt.fun_sum (u:=Finset.univ)
    (fun i _ => (hj i).1.const_mul (B.p i))),?_⟩
  have hi := Finset.sum_nonneg (s:=Finset.univ) fun i _ =>
    mul_nonneg (B.positive i).le (hj i).2
  simp only [mul_add,Finset.sum_add_distrib] at hi he
  linarith only [hi,he]

theorem polynomial [Nonempty ι] {P : ℝ → ℝ} (h : G.Valid A T) (h₀ : G.κ = 0) (hv : Ready A k T) (hs : Standard B.start)
    (hr : Rich B.start) (hm : A.M = prescribed B.start)
    (hx : ∀ i, Trace A (tagFlow B i) k T (K i))
    (hk : ∀ i, Velocity.diagonal B.start i ≤ Velocity.diagonal B.start k)
    (hL : Prices A k T L) (hp : ∀ i, (R i).Valid A (tagFlow B i) k T L)
    (hP : ∀ t ∈ Ioc 0 T, ∀ l, A.p t l ≤ P t)
    (hc : Cooling.Account G A B k T P C) (ht : 0 ≤ T) (f : ι → Scalar d)
    (hf : ∀ i, Poly n (f i)) :
    0 ≤ total G A B k C R T f := by
  have hn : 2 ≤ max 2 n := le_max_left _ _
  refine propagate_many (Q:=fun i => input hn A k (R i))
    (fun i => input_cont hv.valid (hp i) hn) ht
    hv.valid.continuous_M (fun t g => 0 ≤ total G A B k C R t g) ?_ ?_ f
    (fun i => (hf i).mono (le_max_right _ _))
  · exact fun g hg => origin h h₀ hv.valid ht hp hc.initial g hg
  exact fun _ _ ha hab hb F hg hu =>
    hu.trans (segment h h₀ hv hs hr hm hx hk hL hp hP hc ha hab hb hn F hg)

#print axioms polynomial

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
