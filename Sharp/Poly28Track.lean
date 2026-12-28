module
public import Sharp.Poly28Scheme
public import Sharp.Poly28Integrated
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

variable {A : Scheme d} {T : ℝ} {F : ℝ → Scalar d}

/-- What is needed of a single label. The time equation is the full
one even when the auxiliary expectation uses fewer angular fields. -/
structure Trace (A : Scheme d) (ν : Curve d) (T : ℝ) : Prop where
  law : Law A.M ν
  prob : ∀ t, 0 ≤ t → IsProbabilityMeasure (ν t)
  second : ∀ t, 0 ≤ t → SecondMoments (ν t)
  match_axis : ∀ t ∈ Ioc 0 T, Matches A.L (A.M t) (ν t)

def value (A : Scheme d) (ν : Curve d) (t : ℝ) (f : Scalar d) :=
  ∫ x, A.energy t f x ∂ν t

def rate (A : Scheme d) (ν : Curve d) (t : ℝ) (f : Scalar d) :=
  ∫ x, work (A.M t) (A.N t) (A.p t) (A.q t) (A.c t) (A.u t) f x ∂ν t

theorem Valid.initial_value (h : A.Valid T) (hT : 0 ≤ T) (ν : Curve d) (f : Scalar d) :
    0 ≤ A.value ν 0 f := by
  apply integral_nonneg
  intro x
  unfold energy budget
  rw [h.initial,mul_zero,zero_mul,sub_zero]
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (one_div_nonneg.mpr (h.weights _ ⟨le_rfl,hT⟩ i).le) (sq_nonneg _)

theorem Valid.value_cont (h : A.Valid T) (hn : 2 ≤ n) (hv : A.Trace ν T)
    (hf : Running A.M a b (source hn A.q) F) (ha : 0 ≤ a) (hb : b ≤ T) :
    ContinuousOn (fun s => A.value ν s (F s)) (Icc a b) := by
  intro t ht
  obtain ⟨_,hu,_⟩ := h.transport hn hf ha hb ht
  exact hu.mean_cont hv.law (fun _ hx => ha.trans hx.1) ht

theorem Valid.value_rate (h : A.Valid T) (hn : 2 ≤ n) (hv : A.Trace ν T)
    (hf : Running A.M a b (source hn A.q) F) (ha : 0 ≤ a) (hb : b ≤ T)
    (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => A.value ν s (F s)) (A.rate ν t (F t)) t ∧
      0 ≤ A.rate ν t (F t) + A.charge t (Velocity.diagonal (ν t)) := by
  have hu := Ioo_subset_Icc_self ht
  have he : t ∈ Ioc (0:ℝ) T := ⟨ha.trans_lt ht.1,hu.2.trans hb⟩
  have hm := h.transport hn hf ha hb hu
  have := hv.prob t he.1.le
  refine ⟨(hm.integrate hv.law (fun _ hx => ha.trans hx.1) hu he.1).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2),?_⟩
  exact integrated_work h.dim (hv.second t he.1.le) (h.positive t he)
    (h.weights t (Ioc_subset_Icc_self he)) h.mask (hv.match_axis t he) (hf.1 t)
    (hv.law.integrable ((hf.1 t).backward _) _ he.1.le)
    (hv.law.integrable hm.poly.choose_spec _ he.1.le)

#print axioms Valid.value_rate

end Scheme

end Dual

end
end Landau.Sharp
