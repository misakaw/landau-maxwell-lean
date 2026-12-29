module
public import Sharp.SplitHeat29Raw
public import Sharp.SplitHeat29Price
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

open Landau.Velocity.Walk

namespace Profile

variable [NeZero d] {G : Profile} {A : Scheme d} {T : ℝ}
    {ι : Type*} [Fintype ι] {B : Cloud ι d} {C : ℝ → ℝ}

variable {P U I : Space d}

theorem Terminal.upper (h : G.Terminal A B k t C) (hv : MomentFlow ν)
    (he : ν 0 = B.start) (hb : t ≤ 1/2 ∨ G.κ = 0)
    (hc : C t ≤ allowance B.start k t (A.u t) (G.shift k t) G.κ (A.p t) P)
    (hs : 2*G.κ * deriv (Shift.cloudEnergy B k t) 1 ≤
      ∑ i, U i * tagInfo B (tagLogKernel B 0 t) i)
    (hw : ∀ i, 0 ≤ 1/A.p t i - 2*G.shift k t i + U i)
    (hi : ∀ i, tagInfo B (tagLogKernel B 0 t) i ≤ I i) :
    2*A.u t * dissipationAt ν t ≤ price B.start k t (A.u t) (G.shift k t) G.κ (A.p t) P U I := by
  refine le_trans ?_ (price_mono _ _ _ _ _ _ _ _ _ hw hi)
  rw [← total_price h.dim h.standard h.positive _ _ _ _ _ h.weights h.speed]
  have hx := h.raw hv he hb (tilt B.start k t (A.u t) (G.shift k t) G.κ (A.p t))
    (bias B.start k t (A.u t) (G.shift k t) G.κ (A.p t))
  rw [matrix,h.matrix_eq] at hx
  exact hx.trans (sub_le_sub (add_le_add (sub_le_sub (add_le_add hc le_rfl) le_rfl) hs) le_rfl)

/-- Terminal weights can be tuned so that every coefficient of
directional information vanishes. The bound still uses the actual
dissipation of the mixture. -/
theorem Terminal.matched (h : G.Terminal A B k t C) (hv : MomentFlow ν)
    (he : ν 0 = B.start) (hk : G.κ = 0)
    (hp : ∀ i, 1/A.p t i = 2*G.shift k t i) :
    2*A.u t * dissipationAt ν t ≤ C t +
      ∑ i, (2*Delta.α B.start k t (A.u t) 0 0 i -
        A.p t i*Delta.floor B.start k t (A.u t) (G.shift k t i) 0 i) := by
  have hx := h.raw hv he (.inr hk) (tilt B.start k t (A.u t) (G.shift k t) G.κ (A.p t))
    (bias B.start k t (A.u t) (G.shift k t) G.κ (A.p t))
  rw [matrix,h.matrix_eq,add_sub_assoc (C t),
    balance_projected h.dim h.standard h.positive k _ _ h.weights h.speed,hk] at hx
  simp only [mul_zero,zero_mul,add_zero] at hx
  refine hx.trans (le_of_eq ?_)
  rw [add_sub_assoc,← Finset.sum_sub_distrib]
  refine congrArg (C t+·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [hp i]
  unfold Delta.α
  ring

#print axioms Terminal.upper
#print axioms Terminal.matched
end Profile

end SplitHeat
end Dual
end
end Landau.Sharp
