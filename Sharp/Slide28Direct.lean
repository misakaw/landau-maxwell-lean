module
public import Sharp.Drift28Cap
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

namespace Prompt.Slide
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ κ : ℝ}

open Landau.Velocity.Walk
variable [NeZero d] {G : Gauge} {R : Clock} {A : Scheme d} {l : Fin d}
    {ι : Type*} [Fintype ι] {B : Cloud ι d}
    {C : ℝ → ℝ} {p P I : Space d}

theorem direct (h : G.Terminal A B l t C) (hv : MomentFlow ν)
    (he : ν 0 = B.start) (hb : t ≤ 1/2 ∨ G.κ = 0)
    (hc : C t ≤ Delta.allowance B.start l t (A.u t) (G.H t) G.κ (A.p t) P)
    (hw : ∀ i, 0 ≤ 1/A.p t i - 2*G.H t + (0 : Space d) i)
    (hi : ∀ i, tagInfo B (tagLogKernel B 0 t) i ≤ I i) :
    2*A.u t*dissipationAt ν t ≤
      Delta.price B.start l t (A.u t) (G.H t) G.κ (A.p t) P 0 I +
      2*G.κ*deriv (Shift.cloudEnergy B l t) 1 := by
  refine le_trans ?_ (add_le_add (Delta.price_mono _ _ _ _ _ _ _ _ _ hw hi) le_rfl)
  rw [← Delta.total_price h.dim h.standard h.positive _ _ _ _ _ h.weights h.speed]
  have hx := h.raw hv he hb (Delta.tilt B.start l t (A.u t) (G.H t) G.κ (A.p t))
    (Delta.bias B.start l t (A.u t) (G.H t) G.κ (A.p t))
  rw [Gauge.matrix,h.matrix_eq] at hx
  simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
  rw [add_comm (_ - 2*G.H t * _),← add_sub_assoc,add_comm (2*G.κ*deriv _ _)]
  exact hx.trans (sub_le_sub (add_le_add (sub_le_sub (add_le_add hc le_rfl) le_rfl)
    le_rfl) le_rfl)

theorem estimate (hR : R.Valid t) (hv : MomentFlow ν) (he : ν 0 = B.start) (ht : 0 < t)
    (hk : ∀ i, Velocity.diagonal B.start i ≤ Velocity.diagonal B.start l)
    (hm : MinDiffusion B.start δ)
    (hp : ∀ i, 0 < p i) (hl : Turn.Level l p) (h : G.Valid (R.scheme B.start l p t) t)
    (h₀ : G.start (evolve p t 0) B.start l ≤ C 0)
    (hC : ContinuousOn C (Icc 0 t))
    (hD : ∀ s ∈ Ioc 0 t, ∃ r, HasDerivAt C r s ∧
      G.due (R.scheme B.start l p t) B.start l p t s ≤ r)
    (hc : C t ≤ Delta.allowance B.start l t (R.u t) (G.H t) G.κ p P)
    (hb : t ≤ 1/2 ∨ G.κ = 0)
    (hw : ∀ i, 0 ≤ 1/p i - 2*G.H t + (0 : Space d) i) :
    2*R.u t*dissipationAt ν t ≤ Delta.price B.start l t (R.u t) (G.H t) G.κ p P 0
      (chordInfo B.start δ ((d:ℝ)/order d) t) + 2*G.κ*deriv (Shift.cloudEnergy B l t) 1 := by
  have hn : Standard B.start := he ▸ hv.normal 0 le_rfl
  have ha := Gauge.physical hR hv.dim (rich hv.dim hn) hv he ht hk hp hl h h₀ hC hD
  have htop : (R.scheme B.start l p t).p t = p := evolve_top p t
  have hh := direct ha (P:=P) hv he hb (by rw [htop];exact hc)
    (by rw [htop];exact hw) (Delta.chord_bound hv.dim hn hm ht)
  rw [htop] at hh
  exact hh

#print axioms direct
#print axioms estimate

end Prompt.Slide

end Dual

end
end Landau.Sharp
