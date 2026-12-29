module
public import Sharp.SplitHeat29Rate
public import Sharp.SplitHeat29Profile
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

namespace Profile

variable {G : Profile} {A : Scheme d} {T : ℝ}
  {I : Space d} {K : Fin d → Fin d → ℝ → ℝ}

def billAt (G : Profile) (A : Scheme d) (k : Fin d) (t : ℝ) (z : Space d) :=
  bill A.L (A.M t) (G.N A k t) (A.p t) (A.c t) (A.u t) z

def turnAt (G : Profile) (A : Scheme d) (k : Fin d) (t : ℝ) (I : Space d)
    (K : Fin d → Fin d → ℝ → ℝ) :=
  fee k (A.p t) (A.c t) (G.diff t) I + G.charge A k t + extra k K (A.c t) t

theorem bound (h : G.Valid A T) (hv : Ready A k T) (ht : t ∈ Ioc 0 T)
    (hν : Trace A ν k T K) (hx : Tails (ν t)) (hb : ∀ i, i ≠ k → ScoreBound (ν t) i (I i))
    (hf : Poly n f) (hr : Integrable (G.rate A k t f) (ν t)) :
    0 ≤ (∫ x, G.rate A k t f x ∂ν t) + G.billAt A k t (Velocity.diagonal (ν t)) +
      G.turnAt A k t I K := by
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
  have hn := integrated hv ht hν hx hb hf _ (G.diff t) hw
  have hu : Integrable (fun x => w x + g x) (ν t) := hw.add hg
  rw [he,integral_sub hu (integrable_const (G.charge A k t)),integral_add hw hg,
    integral_const,probReal_univ,one_smul,billAt,turnAt]
  unfold w g
  linarith only [hn]

#print axioms bound
end Profile

end SplitHeat
end Dual
end
end Landau.Sharp
