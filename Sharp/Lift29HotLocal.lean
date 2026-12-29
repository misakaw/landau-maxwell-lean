module
public import Sharp.Lift29HotEst
public import Sharp.Lift29HotReverse
public import Sharp.Lift29HotTwist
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
  {W : Form d} {F : ℝ}

/-- Signed correction term coming from the scalar weighted law. -/
def pairRate (A : Scheme d) (μ : Measure (Space d)) (W : Form d) (k : Fin d)
    (t l : ℝ) (z : Space d) (f : Scalar d) :=
  2*l*(1/A.p t k)*W (D k f) - 2/order d * W (spinTotal k f) +
    A.q t k * W (fun x => x k) + 2/order d * (∫ x, twist k z (D k f) x ∂μ)

def addedRate (A : Scheme d) (μ : Measure (Space d)) (W : Form d) (k : Fin d)
    (t l F : ℝ) (z : Space d) :=
  (2/order d)*A.p t k*(∫ x, toll (A.c t) (A.u t) z x ∂μ) -
    4*A.c t*A.p t k*W (fun x => x k) + 2*l*F

theorem local_bound (h : G.Valid A T) (hv : Ready A k T) (ht : t ∈ Ioc 0 T)
    (hν : Trace A ν k T K) (hx : Tails (ν t))
    (hb : ∀ i, i ≠ k → ScoreBound (ν t) i (I i)) (hw : Capacity (ν t) W F)
    (hl : ∀ i, i ≠ k → A.p t i = l) (hq : A.q t k = A.c t*(l-2*A.p t k))
    (hf : Poly n f) (hz : z k = 0) {J : ℝ}
    (ha : 0 ≤ J + ∫ x, debit k (A.p t) (A.c t) f x ∂ν t)
    (hr : Integrable (G.rate A k t f) (ν t)) :
    0 ≤ ((∫ x, G.rate A k t f x + kick (A.p t) (forcing k (A.p t) z) (A.u t) f x ∂ν t) -
      2*pairRate A (ν t) W k t l z f) + (G.billAt A k t (Velocity.diagonal (ν t)) +
        (fee k (A.p t) (A.c t) (G.diff t) I + G.charge A k t + J)) +
      addedRate A (ν t) W k t l F z := by
  have hu := retain h hv ht hν hx hb hf z ha hr
  have hi := hv.valid.weights t (Ioc_subset_Icc_self ht)
  have hh := reverse_total hv.valid.dim hx hw hi hl hf (A.c t)
  have he := balance_charge hx hz (A.p t) hf (A.c t) (A.u t)
  rw [integral_add hr (hx.poly (kick_poly _ _ _ hf)),pairRate,addedRate,hq]
  linear_combination hu + hh - he

#print axioms local_bound

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
