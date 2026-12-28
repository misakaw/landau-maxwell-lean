module
public import Sharp.Poly28Track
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

namespace Scheme

variable {A : Scheme d} {T : ℝ} {ι : Type*} [Fintype ι]
    {w : ι → ℝ} {ξ : ι → Curve d} {C : ℝ → ℝ}

def total (A : Scheme d) (w : ι → ℝ) (ξ : ι → Curve d) (C : ℝ → ℝ)
    (t : ℝ) (f : ι → Scalar d) :=
  C t + ∑ i, w i * A.value (ξ i) t (f i)

structure Account (A : Scheme d) (T : ℝ) (w : ι → ℝ) (ξ : ι → Curve d) (C : ℝ → ℝ) :
    Prop where
  initial : 0 ≤ C 0
  cont : ContinuousOn C (Icc 0 T)
  cover : ∀ t ∈ Ioc 0 T, ∃ r, HasDerivAt C r t ∧
    (∑ i, w i * A.charge t (Velocity.diagonal (ξ i t))) ≤ r

theorem rise {f : ℝ → ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hr : ∀ t ∈ Ioo a b, ∃ r, HasDerivAt f r t ∧ 0 ≤ r) :
    f a ≤ f b := by
  rcases hab.eq_or_lt with h|h
  · exact h ▸ le_rfl
  have hh (t) (ht : t ∈ Ioo a b) : HasDerivAt f (deriv f t) t :=
    (hr t ht).choose_spec.1.differentiableAt.hasDerivAt
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f (deriv f) h hc hh
  obtain ⟨r,hf,hp⟩ := hr t ht
  rw [hf.deriv] at he
  have hg : 0 ≤ (f b - f a)/(b-a) := he ▸ hp
  have hu := (le_div_iff₀ (sub_pos.mpr h)).mp hg
  rw [zero_mul] at hu
  exact sub_nonneg.mp hu

theorem Valid.segment (h : A.Valid T) (hn : 2 ≤ n) (hw : ∀ i, 0 ≤ w i)
    (hv : ∀ i, A.Trace (ξ i) T) (hc : A.Account T w ξ C)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (F : ι → ℝ → Scalar d) (hf : ∀ i, Running A.M a b (source hn A.q) (F i)) :
    A.total w ξ C a (fun i => F i a) ≤ A.total w ξ C b (fun i => F i b) := by
  apply rise (f:=fun t => A.total w ξ C t (fun i => F i t)) hab
  · exact (hc.cont.mono (Icc_subset_Icc ha hb)).add (continuousOn_finsetSum _
      fun i _ => continuousOn_const.mul (h.value_cont hn (hv i) (hf i) ha hb))
  intro t ht
  have hs := fun i => h.value_rate hn (hv i) (hf i) ha hb ht
  obtain ⟨r,hr,he⟩ := hc.cover t ⟨ha.trans_lt ht.1,ht.2.le.trans hb⟩
  refine ⟨_,hr.add (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ =>
    (hs i).1.const_mul (w i))),?_⟩
  have hi := Finset.sum_nonneg (s:=Finset.univ) fun i _ =>
    mul_nonneg (hw i) (hs i).2
  simp only [mul_add,Finset.sum_add_distrib] at hi
  linarith only [hi,he]

/-- A deterministic positive-time certificate for all polynomial test
families. The number of labels does not enter the comparison. -/
theorem Valid.polynomial (h : A.Valid T) (ht : 0 ≤ T) (hw : ∀ i, 0 ≤ w i)
    (hv : ∀ i, A.Trace (ξ i) T) (hc : A.Account T w ξ C)
    (f : ι → Scalar d) (hf : ∀ i, Poly n (f i)) :
    0 ≤ A.total w ξ C T f := by
  have hn : 2 ≤ max 2 n := le_max_left _ _
  refine propagate (Q:=source hn A.q) (source_cont hn h.continuous_q) ht
    h.continuous_M (fun t g => 0 ≤ A.total w ξ C t g) ?_ ?_ f
    (fun i => (hf i).mono (le_max_right _ _))
  · intro g _
    exact add_nonneg hc.initial (Finset.sum_nonneg fun i _ =>
      mul_nonneg (hw i) (h.initial_value ht (ξ i) (g i)))
  exact fun _ _ ha hab hb F hg hs => hs.trans (h.segment hn hw hv hc ha hab hb F hg)

#print axioms Valid.polynomial

end Scheme

end Dual

end
end Landau.Sharp
