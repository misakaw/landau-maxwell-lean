module
public import Sharp.SplitHeat29OrbitScheme
public import Sharp.SplitHeat29OrbitRate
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

variable {G : Profile} {A : Scheme d} {T : ℝ}
    {I : Space d} {K : Fin d → Fin d → ℝ → ℝ}

theorem bound (h : G.Valid A T) (hv : Ready A k T) (ht : t ∈ Ioc 0 T)
    (hν : Trace A ν k T K) (hx : Tails (ν t)) (hb : ∀ i, i ≠ k → ScoreBound (ν t) i (I i))
    (hf : Poly n f) (hr : Integrable (rate G A k t f) (ν t)) :
    0 ≤ (∫ x, rate G A k t f x ∂ν t) + billAt G A k t (Velocity.diagonal (ν t)) +
      turnAt G A k t I := by
  have := hν.prob _ ht.1.le
  let w := work (A.M t) (N G A k t) (A.p t) (A.q t) (A.c t) (A.u t) f
  let g := correction k (A.p t) (G.diff t) f
  have hg : Integrable g (ν t) := hx.poly (correction_poly _ _ _ hf)
  have hd := (hx.poly (cold_poly k hf)).const_mul (A.c t)
  have hm := (hx.poly (mixed_poly k (A.M t) hf)).const_mul (4*A.u t)
  have he : rate G A k t f = fun x => w x + g x + A.c t*coldAction k f x +
      4*A.u t*mixed k (A.M t) f x - G.charge A k t :=
    funext (corrected G A k (h.positive _ ht) f)
  have hw : Integrable w (ν t) := by
    refine ((((hr.add (integrable_const (G.charge A k t))).sub hm).sub hd).sub hg).congr
      (ae_of_all _ ?_)
    intro x
    simp only [Pi.sub_apply,Pi.add_apply,he,sub_add_cancel,add_sub_cancel_right]
  have hn := integrated hv ht hν hx hb hf _ (G.diff t) hw
  have hu : Integrable (fun x => w x + g x) (ν t) := hw.add hg
  have hv' : Integrable (fun x => w x + g x + A.c t*coldAction k f x) (ν t) := hu.add hd
  have hw' : Integrable (fun x => w x + g x + A.c t*coldAction k f x +
      4*A.u t*mixed k (A.M t) f x) (ν t) := hv'.add hm
  rw [he,integral_sub hw' (integrable_const (G.charge A k t)),integral_add hv' hm,
    integral_add hu hd,integral_add hw hg,integral_const_mul,integral_const_mul,
    integral_const,probReal_univ,one_smul,billAt,turnAt]
  unfold w g
  linarith only [hn]

#print axioms bound

end Orbit

end SplitHeat
end Dual
end
end Landau.Sharp
