module
public import Sharp.Drift28Price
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

open Landau.Velocity.Walk

namespace Delta

variable [NeZero d] {G : Gauge} {A : Scheme d} {k : Fin d}
    {ι : Type*} [Fintype ι] {B : Cloud ι d}
    {C : ℝ → ℝ} {P U I : Space d}

theorem Gauge.Terminal.upper (h : G.Terminal A B k t C) (hv : MomentFlow ν)
    (he : ν 0 = B.start) (hb : t ≤ 1/2 ∨ G.κ = 0)
    (hc : C t ≤ allowance B.start k t (A.u t) (G.H t) G.κ (A.p t) P)
    (hs : 2*G.κ * deriv (Shift.cloudEnergy B k t) 1 ≤
      ∑ i, U i * tagInfo B (tagLogKernel B 0 t) i)
    (hw : ∀ i, 0 ≤ 1/A.p t i - 2*G.H t + U i)
    (hi : ∀ i, tagInfo B (tagLogKernel B 0 t) i ≤ I i) :
    2*A.u t * dissipationAt ν t ≤ price B.start k t (A.u t) (G.H t) G.κ (A.p t) P U I := by
  refine le_trans ?_ (price_mono _ _ _ _ _ _ _ _ _ hw hi)
  rw [← total_price h.dim h.standard h.positive _ _ _ _ _ h.weights h.speed]
  have hx := h.raw hv he hb (tilt B.start k t (A.u t) (G.H t) G.κ (A.p t))
    (bias B.start k t (A.u t) (G.H t) G.κ (A.p t))
  rw [Gauge.matrix,h.matrix_eq] at hx
  exact hx.trans (sub_le_sub (add_le_add (sub_le_sub (add_le_add hc le_rfl) le_rfl) hs) le_rfl)

theorem chord_bound (hd : 2 ≤ d) (hs : Standard B.start) {δ : ℝ}
    (hm : MinDiffusion B.start δ) (ht : 0 < t) (i : Fin d) :
    tagInfo B (tagLogKernel B 0 t) i ≤ chordInfo B.start δ ((d:ℝ)/order d) t i := by
  have h₀ : MinDiffusion B.start 0 := ⟨le_rfl,zero_le_one,hs.diffusivity_nonneg hd⟩
  have hu := tag_logs_of_deriv hd hs h₀ (fun j => tag_branch_derivative hd hs h₀ (B.z j)) ht
  obtain ⟨hl,hh,hb⟩ := chord_top hd hs hm
  exact tag_info_bound fun j => chord_tag_info hd hs hm hl hh hb ht j i
    (tag_prepared hd hs h₀ ht j).1 (hu j).2

#print axioms Gauge.Terminal.upper
#print axioms chord_bound

end Delta

end Dual

end
end Landau.Sharp
