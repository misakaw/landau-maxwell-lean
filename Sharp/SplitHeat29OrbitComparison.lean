module
public import Sharp.SplitHeat29OrbitPotential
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

/-- Comparison for the physical solution with no regularity conditions on
the initial cloud apart from the moment normalization in the flow. -/
theorem comparison (hv : MomentFlow ν) (he : ν 0 = B.start) (ht : 0 < t)
    (hk : ∀ i, Velocity.diagonal B.start i ≤ Velocity.diagonal B.start k)
    {δ : ℝ} (hm : MinDiffusion B.start δ) {p : Space d} (hp : ∀ i, 0 < p i)
    (heq : ∀ i, 1/p i = 2*G.shift k t i)
    (ha : A = clock.scheme B.start k p t)
    (hb : t ≤ 1/2 ∨ G.κ = 0) (h : G.Valid A t)
    (h₀ : 0 ≤ C 0)
    (hc : ContinuousOn (fun s => potential G A B.start k s + C s) (Icc 0 t))
    (hr : ∀ s ∈ Ioo 0 t, ∃ v,
      HasDerivAt (fun u => potential G A B.start k u + C u) v s ∧
      due G A B.start k s (chordInfo B.start δ ((d:ℝ)/order d) s) ≤ v) :
    ScaledD ν t ≤ principal G A B.start k t + C t + remainder G A B k t := by
  have hs : Standard B.start := he ▸ hv.normal 0 le_rfl
  have hl : Level k p := by
    intro i j hi hj
    apply inv_injective
    simpa only [one_div] using (show 1/p i = 1/p j by
      simp only [heq,Profile.shift,two,ite_eq_right hi,ite_eq_right hj])
  subst A
  let S := clock.scheme B.start k p t
  have hstart : G.toGauge.start (evolve p t 0) B.start k ≤
      potential G S B.start k 0 + C 0 := by
    rw [potential_zero G S B.start k (clock_valid t).initial]
    exact le_add_of_nonneg_right h₀
  have hu := physical (clock_valid t) hv.dim (rich hv.dim hs) hv he ht hk hp hl h hm
    (C:=fun s => potential G S B.start k s + C s) hstart hc hr
  have hx : ∀ i, 1/S.p t i = 2*G.shift k t i := by
    change ∀ i, 1/evolve p t t i = _
    rw [evolve_top]
    exact heq
  have hz := hu.matched hv he hb hx
  rw [price_sub] at hz
  rw [← scaled]
  change 2*S.u t*dissipationAt ν t ≤ _
  linarith only [hz]

#print axioms comparison

end Orbit

end SplitHeat
end Dual
end
end Landau.Sharp
