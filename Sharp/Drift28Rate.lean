module
public import Sharp.Drift28Gauge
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

namespace Delta.Gauge

open Turn

variable {G : Gauge} {A : Scheme d} {T : ℝ} {k : Fin d} {K : Fin d → Fin d → ℝ → ℝ}

/-- Applying the angular square estimate after the scalar heat
perturbation. The derivative of the forcing contributes a constant. -/
theorem bound (G : Gauge) (h : Ready A k T) (ht : t ∈ Ioc 0 T)
    (hv : Trace A ν k T K) (hf : Poly n f) (hw : Integrable (G.rate A t f) (ν t)) :
    0 ≤ (∫ x, G.rate A t f x ∂ν t) + (G.cost A t (Velocity.diagonal (ν t)) +
      2*G.H t * (∑ i, A.q t i) + extra k K (A.c t) t) := by
  have ht' := Ioc_subset_Icc_self ht
  have hv' := h.valid
  have := hv.prob _ ht.1.le
  have hi := bill_integral (hv.second _ ht.1.le) A.L (A.M t) (G.N A t) (A.p t) (A.c t) (A.u t)
  have ha := expenditure hv' ht' hv.law hv.prob hv.turn hf (A.c t)
  let w := work (A.M t) (G.N A t) (A.p t) (A.q t) (A.c t) (A.u t) f
  let a := 2*G.H t * ∑ i, A.q t i
  have hW : Integrable w (ν t) := by
    have hh := hw.add (integrable_const (μ:=ν t) a)
    refine hh.congr (ae_of_all _ fun x => ?_)
    exact sub_add_cancel (w x) a
  have he : (∫ x, debit k (A.p t) (A.c t) f x ∂ν t) ≤
      (∫ x, w x ∂ν t) + G.cost A t (Velocity.diagonal (ν t)) := by
    unfold cost
    rw [← hi.2,← integral_add hW hi.1]
    refine integral_mono (hv.law.integrable (debit_poly _ _ _ hf) _ ht.1.le)
      (hW.add hi.1) ?_
    intro x
    simp only [w,Scheme.q,h.mask]
    exact local_debit hv'.dim (hv'.positive _ ht) (hv'.weights _ ht') (h.level _ ht')
      _ _ _ hf.smooth x
  change 0 ≤ (∫ x, w x - a ∂ν t) + (G.cost A t (Velocity.diagonal (ν t)) + a + _)
  rw [integral_sub hW (integrable_const a),integral_const,probReal_univ,one_smul]
  linarith only [ha,he]

#print axioms bound

end Delta.Gauge

end Dual

end
end Landau.Sharp
