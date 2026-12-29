module
public import Sharp.SplitHeat29OrbitRaw
public import Sharp.SplitHeat29OrbitPrice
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

open Landau.Velocity.Walk

variable [NeZero d] {G : Profile} {A : Scheme d} {T : ℝ}
    {ι : Type*} [Fintype ι] {B : Cloud ι d} {C : ℝ → ℝ}

/-- The cost of the directional initial variation and the terminal
angular derivatives, after averaging over labels. -/
def remainder (G : Profile) (A : Scheme d) (B : Cloud ι d) (k : Fin d) (t : ℝ) :=
  2*G.κ*deriv (Shift.cloudEnergy B k t) 1 + A.u t*totalSpin B (tagLogKernel B 0 t) k

theorem Terminal.upper (h : Terminal G A B k t C) (hv : MomentFlow ν)
    (he : ν 0 = B.start) (hb : t ≤ 1/2 ∨ G.κ = 0) {P U I : Space d} {e : ℝ}
    (hc : C t ≤ allowance B.start k t (A.u t) (G.shift k t) G.κ (A.p t) P)
    (hs : remainder G A B k t ≤ e + ∑ i, U i * tagInfo B (tagLogKernel B 0 t) i)
    (hw : ∀ i, 0 ≤ 1/A.p t i - 2*G.shift k t i + U i)
    (hi : ∀ i, tagInfo B (tagLogKernel B 0 t) i ≤ I i) :
    2*A.u t * dissipationAt ν t ≤
      price B.start k t (A.u t) (G.shift k t) G.κ (A.p t) P U I + e := by
  refine le_trans ?_ (add_le_add (price_mono _ _ _ _ _ _ _ _ _ hw hi) le_rfl)
  rw [← total_price h.dim h.standard h.positive _ _ _ _ _ h.weights h.speed]
  have hx := h.raw hv he hb (tilt B.start k t (A.u t) (G.shift k t) G.κ (A.p t))
    (bias B.start k t (A.u t) (G.shift k t) G.κ (A.p t))
  rw [Profile.matrix,h.matrix_eq] at hx
  unfold remainder at hs
  linarith only [hx,hc,hs]

theorem Terminal.matched (h : Terminal G A B k t C) (hv : MomentFlow ν)
    (he : ν 0 = B.start) (hb : t ≤ 1/2 ∨ G.κ = 0)
    (hp : ∀ i, 1/A.p t i = 2*G.shift k t i) :
    2*A.u t * dissipationAt ν t ≤ C t +
      (∑ i, (2*α B.start k t (A.u t) 0 G.κ i -
        A.p t i*floor B.start k t (A.u t) (G.shift k t i) G.κ i)) + remainder G A B k t := by
  have hx := h.raw hv he hb (tilt B.start k t (A.u t) (G.shift k t) G.κ (A.p t))
    (bias B.start k t (A.u t) (G.shift k t) G.κ (A.p t))
  rw [Profile.matrix,h.matrix_eq] at hx
  have hp' := balance_projected h.dim h.standard h.positive k
    (tagInfo B (tagLogKernel B 0 t)) _ h.weights h.speed (G.shift k t) G.κ
  have hq :
      (∑ i, ((1/A.p t i)*(tagInfo B (tagLogKernel B 0 t) i-1/clockVar B.start t i) +
        2*α B.start k t (A.u t) (G.shift k t i) G.κ i -
        A.p t i*floor B.start k t (A.u t) (G.shift k t i) G.κ i)) -
        (∑ i, 2*G.shift k t i * tagInfo B (tagLogKernel B 0 t) i) =
      ∑ i, (2*α B.start k t (A.u t) 0 G.κ i -
        A.p t i*floor B.start k t (A.u t) (G.shift k t i) G.κ i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hp i]
    unfold α
    ring
  unfold remainder
  linarith only [hx,hp',hq]

#print axioms Terminal.upper
#print axioms Terminal.matched

end Orbit

end SplitHeat
end Dual
end
end Landau.Sharp
