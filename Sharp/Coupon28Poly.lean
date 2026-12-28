module
public import Sharp.Coupon28Rate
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

namespace Turn

variable {A : Scheme d} {T : ℝ} {k : Fin d}
    {ι : Type*} [Fintype ι] {K : ι → Fin d → Fin d → ℝ → ℝ}
    {w : ι → ℝ} {ξ : ι → Curve d} {C : ℝ → ℝ}

structure Costs (A : Scheme d) (k : Fin d) (T : ℝ) (w : ι → ℝ) (ξ : ι → Curve d)
    (K : ι → Fin d → Fin d → ℝ → ℝ) (C : ℝ → ℝ) : Prop where
  initial : 0 ≤ C 0
  cont : ContinuousOn C (Icc 0 T)
  cover : ∀ t ∈ Ioc 0 T, ∃ r, HasDerivAt C r t ∧
    (∑ i, w i * (A.charge t (Velocity.diagonal (ξ i t)) + extra k (K i) (A.c t) t)) ≤ r

theorem Ready.segment (h : Ready A k T) (hn : 2 ≤ n) (hw : ∀ i, 0 ≤ w i)
    (hv : ∀ i, Trace A (ξ i) k T (K i)) (hc : Costs A k T w ξ K C)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (F : ι → ℝ → Scalar d) (hf : ∀ i, Running A.M a b (source hn A.q) (F i)) :
    A.total w ξ C a (fun i => F i a) ≤ A.total w ξ C b (fun i => F i b) := by
  have hg (i : ι) (s : ℝ) (hs : s ∈ Icc a b) := h.valid.transport hn (hf i) ha hb hs
  have hu : Icc a b ⊆ Ici 0 := fun _ hx => ha.trans hx.1
  apply Scheme.rise (f:=fun t => A.total w ξ C t (fun i => F i t)) hab
  · apply (hc.cont.mono (Icc_subset_Icc ha hb)).add
    refine continuousOn_finsetSum _ fun i _ => continuousOn_const.mul ?_
    intro s hs
    obtain ⟨_,hj,_⟩ := hg i s hs
    exact hj.mean_cont (hv i).law hu hs
  intro t ht
  have ht' : t ∈ Ioc 0 T := ⟨ha.trans_lt ht.1,ht.2.le.trans hb⟩
  have hh := fun i => hg i t (Ioo_subset_Icc_self ht)
  have hs (i : ι) : HasDerivAt (fun s => A.value (ξ i) s (F i s)) (A.rate (ξ i) t (F i t)) t :=
    ((hh i).integrate (hv i).law hu (Ioo_subset_Icc_self ht) ht'.1).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  obtain ⟨r,hr,he⟩ := hc.cover t ht'
  refine ⟨_,hr.add (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ =>
    (hs i).const_mul (w i))),?_⟩
  have hi := Finset.sum_nonneg (s:=Finset.univ) fun i _ =>
    mul_nonneg (hw i) (h.rate ht' (hv i) ((hf i).1 t)
      ((hv i).law.integrable (hh i).poly.choose_spec t ht'.1.le))
  simp only [mul_add,Finset.sum_add_distrib] at hi he
  linarith only [hi,he]

/-- The transverse mask on a nonsymmetric law has an explicit added
cost. No rotational invariance is assumed for any of the labels. -/
theorem Ready.polynomial (h : Ready A k T) (ht : 0 ≤ T) (hw : ∀ i, 0 ≤ w i)
    (hv : ∀ i, Trace A (ξ i) k T (K i)) (hc : Costs A k T w ξ K C)
    (f : ι → Scalar d) (hf : ∀ i, Poly n (f i)) :
    0 ≤ A.total w ξ C T f := by
  have hn : 2 ≤ max 2 n := le_max_left _ _
  refine propagate (Q:=source hn A.q) (source_cont hn h.valid.continuous_q) ht
    h.valid.continuous_M (fun t g => 0 ≤ A.total w ξ C t g) ?_ ?_ f
    (fun i => (hf i).mono (le_max_right _ _))
  · intro g _
    exact add_nonneg hc.initial (Finset.sum_nonneg fun i _ =>
      mul_nonneg (hw i) (h.valid.initial_value ht (ξ i) (g i)))
  exact fun _ _ ha hab hb F hg hs => hs.trans (h.segment hn hw hv hc ha hab hb F hg)

#print axioms Ready.polynomial

end Turn

end Dual

end
end Landau.Sharp
