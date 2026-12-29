module
public import Sharp.SplitHeat29OrbitCharge
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular
variable {n m l : ℕ} {f g : Space d → ℝ} {i j k : Fin d}

namespace SplitHeat
open Turn

namespace Orbit

variable {I : Space d} {A : Scheme d} {T : ℝ} {K : Fin d → Fin d → ℝ → ℝ}

/-- Combining the two angular charges without a separate estimate
on the initial angular momentum. -/
theorem integrated (h : Ready A k T) (ht : t ∈ Ioc 0 T) (hv : Trace A ν k T K)
    (hx : Tails (ν t)) (hb : ∀ i, i ≠ k → ScoreBound (ν t) i (I i)) (hf : Poly n f)
    (N : Space d) (v : ℝ)
    (hw : Integrable (work (A.M t) N (A.p t) (A.q t) (A.c t) (A.u t) f) (ν t)) :
    0 ≤ (∫ x, work (A.M t) N (A.p t) (A.q t) (A.c t) (A.u t) f x ∂ν t) +
      (∫ x, correction k (A.p t) v f x ∂ν t) +
      A.c t*(∫ x, coldAction k f x ∂ν t) +
      4*A.u t*(∫ x, mixed k (A.M t) f x ∂ν t) +
      (bill A.L (A.M t) N (A.p t) (A.c t) (A.u t) (Velocity.diagonal (ν t)) +
        fee k (A.p t) (A.c t) v I + scatter k (A.M t) (A.p t) I (A.u t)) := by
  have ht' := Ioc_subset_Icc_self ht
  have hv' := h.valid
  have := hv.prob _ ht.1.le
  have hp := hv'.weights _ ht'
  have hi := bill_integral (hv.second _ ht.1.le) A.L (A.M t) N (A.p t) (A.c t) (A.u t)
  have ha := angular_charge hv'.dim hx hb hp hf (A.M t) (A.c t) (A.u t)
  have he : (∫ x, debit k (A.p t) (A.c t) f x ∂ν t) +
      (2/order d)*(∫ x, boxes k (A.p t) (A.c t) f x ∂ν t) ≤
      (∫ x, work (A.M t) N (A.p t) (A.q t) (A.c t) (A.u t) f x ∂ν t) +
      bill A.L (A.M t) N (A.p t) (A.c t) (A.u t) (Velocity.diagonal (ν t)) := by
    have hq := (hx.poly (boxes_poly k (A.p t) (A.c t) hf)).const_mul (2/order d)
    have hd := hx.poly (debit_poly k (A.p t) (A.c t) hf)
    rw [← hi.2,← integral_add hw hi.1,← integral_const_mul,← integral_add hd hq]
    refine integral_mono (hd.add hq) (hw.add hi.1) ?_
    intro x
    simp only [Scheme.q,h.mask]
    exact local_angular hv'.dim (hv'.positive _ ht) hp (h.level _ ht') _ _ _ hf.smooth x
  have hc := correction_bound hv'.dim hx hb (hp k) hf (A.c t) v
  linarith only [ha,he,hc]

#print axioms integrated

end Orbit

end SplitHeat
end Dual
end
end Landau.Sharp
