module
public import Sharp.Coupon28Debit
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

variable {A : Scheme d} {T : ℝ} {k : Fin d} {K : Fin d → Fin d → ℝ → ℝ}
  {F : ℝ → Scalar d}

theorem debit_poly (k : Fin d) (p : Space d) (c : ℝ) (hf : Poly n f) :
    Poly (n*2) (debit k p c f) := by
  unfold debit
  refine Poly.smul _ (Poly.sum (F:=fun i x => ∑ j, missing k i j *
    test p i j (c/2) (rot i j f) x) Finset.univ fun i _ => ?_)
  refine Poly.sum (F:=fun j x => missing k i j * test p i j (c/2) (rot i j f) x)
    Finset.univ fun j _ => ?_
  have hh : Poly (n*2) (dirichlet p (rot i j f)) :=
    Poly.sum (F:=fun l v => (1/p l)*(D l (rot i j f) v)^2) Finset.univ fun l _ =>
      ((((hf.spin i j).dx l).pow 2).smul _)
  have hx := (((hf.spin i j).spin i j).mono (show n ≤ n*2 by omega)).smul (2*(c/2))
  exact (hh.sub hx).smul _

structure Trace (A : Scheme d) (ν : Curve d) (k : Fin d) (T : ℝ)
    (K : Fin d → Fin d → ℝ → ℝ) : Prop where
  law : Law A.M ν
  prob : ∀ t, 0 ≤ t → IsProbabilityMeasure (ν t)
  second : ∀ t, 0 ≤ t → SecondMoments (ν t)
  turn : ∀ i j, missing k i j ≠ 0 → Account A ν i j T (K i j)

structure Ready (A : Scheme d) (k : Fin d) (T : ℝ) : Prop where
  valid : A.Valid T
  mask : A.L = star k
  level : ∀ t ∈ Icc 0 T, Level k (A.p t)

theorem Ready.rate (h : Ready A k T) (ht : t ∈ Ioc 0 T) (hv : Trace A ν k T K)
    (hf : Poly n f)
    (hw : Integrable (work (A.M t) (A.N t) (A.p t) (A.q t) (A.c t) (A.u t) f) (ν t)) :
    0 ≤ A.rate ν t f + (A.charge t (Velocity.diagonal (ν t)) + extra k K (A.c t) t) := by
  have ht' := Ioc_subset_Icc_self ht
  have hv' := h.valid
  have := hv.prob _ ht.1.le
  have hi := bill_integral (hv.second _ ht.1.le) A.L (A.M t) (A.N t) (A.p t) (A.c t) (A.u t)
  have ha := expenditure hv' ht' hv.law hv.prob hv.turn hf (A.c t)
  have he : (∫ x, debit k (A.p t) (A.c t) f x ∂ν t) ≤
      A.rate ν t f + A.charge t (Velocity.diagonal (ν t)) := by
    unfold Scheme.rate Scheme.charge
    rw [← hi.2,← integral_add hw hi.1]
    refine integral_mono (hv.law.integrable (debit_poly _ _ _ hf) _ ht.1.le)
      (hw.add hi.1) ?_
    intro x
    simp only [Scheme.q,h.mask]
    exact local_debit hv'.dim (hv'.positive _ ht) (hv'.weights _ ht') (h.level _ ht')
      _ _ _ hf.smooth x
  linarith only [ha,he]

#print axioms Ready.rate

end Turn

end Dual

end
end Landau.Sharp
