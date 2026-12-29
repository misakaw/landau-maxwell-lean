module
public import Sharp.Lift29HotFace
public import Sharp.Lift29HotSum
public import Sharp.SplitHeat29Smooth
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

variable {G : Profile} {A : Scheme d} {I : Space d} {K : Fin d → Fin d → ℝ → ℝ}

theorem with_squares (h : Ready A k T) (ht : t ∈ Ioc 0 T) (hv : Trace A ν k T K)
    (hx : Tails (ν t)) (hb : ∀ i, i ≠ k → ScoreBound (ν t) i (I i)) (hf : Poly n f)
    (N : Space d) (v : ℝ) (z : Space d) {J : ℝ} (ha :
      0 ≤ J + ∫ x, debit k (A.p t) (A.c t) f x ∂ν t)
    (hw : Integrable (work (A.M t) N (A.p t) (A.q t) (A.c t) (A.u t) f) (ν t)) :
    (2/order d)*((∫ x, reverseBoxes k (A.p t) (A.c t) f x ∂ν t) -
      (∫ x, extraBox k (A.p t) (A.c t) z f x ∂ν t)) ≤ (∫ x, work (A.M t) N (A.p t) (A.q t) (A.c t) (A.u t) f x ∂ν t) +
      (∫ x, correction k (A.p t) v f x ∂ν t) +
      (bill A.L (A.M t) N (A.p t) (A.c t) (A.u t) (Velocity.diagonal (ν t)) +
        fee k (A.p t) (A.c t) v I + J) := by
  have ht' := Ioc_subset_Icc_self ht
  have hv' := h.valid
  have := hv.prob _ ht.1.le
  have hp := hv'.weights _ ht'
  have hi := bill_integral (hv.second _ ht.1.le) A.L (A.M t) N (A.p t) (A.c t) (A.u t)
  have he : (∫ x, debit k (A.p t) (A.c t) f x ∂ν t) +
      (2/order d)*((∫ x, boxes k (A.p t) (A.c t) f x ∂ν t) +
        (∫ x, reverseBoxes k (A.p t) (A.c t) f x ∂ν t)) ≤
      (∫ x, work (A.M t) N (A.p t) (A.q t) (A.c t) (A.u t) f x ∂ν t) +
      bill A.L (A.M t) N (A.p t) (A.c t) (A.u t) (Velocity.diagonal (ν t)) := by
    have hw₁ := hx.poly (boxes_poly k (A.p t) (A.c t) hf)
    have hw₂ := hx.poly (reverse_poly k (A.p t) (A.c t) hf)
    have hw₃ : Integrable (fun x => boxes k (A.p t) (A.c t) f x +
        reverseBoxes k (A.p t) (A.c t) f x) (ν t) := hw₁.add hw₂
    have hq := hw₃.const_mul (2/order d)
    rw [← integral_add hw₁ hw₂]
    have hd := hx.poly (debit_poly k (A.p t) (A.c t) hf)
    rw [← hi.2,← integral_add hw hi.1,← integral_const_mul,← integral_add hd hq]
    refine integral_mono (hd.add hq) (hw.add hi.1) ?_
    intro x
    simp only [Scheme.q,h.mask]
    exact joint_bound hv'.dim (hv'.positive _ ht) hp (h.level _ ht') _ _ _ hf.smooth x
  have hc := translated hv'.dim hx hb (hp k) hf (A.c t) v z
  linarith only [ha,he,hc]

theorem retain (h : G.Valid A T) (hv : Ready A k T) (ht : t ∈ Ioc 0 T)
    (hν : Trace A ν k T K) (hx : Tails (ν t)) (hb : ∀ i, i ≠ k → ScoreBound (ν t) i (I i))
    (hf : Poly n f) (z : Space d) {J : ℝ}
    (ha : 0 ≤ J + ∫ x, debit k (A.p t) (A.c t) f x ∂ν t)
    (hr : Integrable (G.rate A k t f) (ν t)) :
    (2/order d)*((∫ x, reverseBoxes k (A.p t) (A.c t) f x ∂ν t) -
      (∫ x, extraBox k (A.p t) (A.c t) z f x ∂ν t)) ≤ (∫ x, G.rate A k t f x ∂ν t) + G.billAt A k t (Velocity.diagonal (ν t)) +
      (fee k (A.p t) (A.c t) (G.diff t) I + G.charge A k t + J) := by
  have := hν.prob _ ht.1.le
  let w := work (A.M t) (G.N A k t) (A.p t) (A.q t) (A.c t) (A.u t) f
  let g := correction k (A.p t) (G.diff t) f
  have hg : Integrable g (ν t) := hx.poly (correction_poly _ _ _ hf)
  have he : G.rate A k t f = fun x => w x + g x - G.charge A k t :=
    funext (G.corrected A k (h.positive _ ht) f)
  have hw : Integrable w (ν t) := by
    refine ((hr.add (integrable_const (G.charge A k t))).sub hg).congr (ae_of_all _ ?_)
    intro x
    simp only [Pi.sub_apply,Pi.add_apply,he,sub_add_cancel,add_sub_cancel_right]
  have hn := with_squares hv ht hν hx hb hf _ (G.diff t) z ha hw
  have hu : Integrable (fun x => w x + g x) (ν t) := hw.add hg
  rw [he,integral_sub hu (integrable_const (G.charge A k t)),integral_add hw hg,
    integral_const,probReal_univ,one_smul,Profile.billAt]
  unfold w g
  linarith only [hn]

#print axioms retain

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
