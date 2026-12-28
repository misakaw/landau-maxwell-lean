module
public import Sharp.ThinWindow28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Thin

open Landau.Dynamics Landau.Velocity.Atom

open Landau.Sharp.Small

def Tests (d : ℕ) [NeZero d] (hd : 2 ≤ d) (f : ℝ → ℝ) (h : ℝ) : Prop :=
  ∀ ρ : Measure (Space d), ∀ hs : Standard ρ, FewAtoms ρ → InteriorData ρ →
    ∀ τ, NarrowWindow ρ τ → scale τ ≤ 13/16 →
      ∀ i, (d:ℝ)/2 < diagonal ρ i →
        (τ ≤ h → diffusivity ρ i < f τ*τ) →
        (d:ℝ)+1 < priced hd hs τ i → WalkBound ρ τ ((d:ℝ)+1)

/-- Exact reduction of the all-time sharp constant. A candidate test can
be omitted when either of the two scalar inequalities rules it out. -/
theorem cutoff [NeZero d] (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : ∀ᶠ t in 𝓝[>] (0:ℝ), Safe d (f t) t) :
    ∃ h : ℝ, 0 < h ∧ ∀ b ∈ Ioc 0 h,
      (Twin.bestConstant d = (d:ℝ)+1 ↔ Tests d hd f b) := by
  obtain ⟨h,hh,hu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hf
  refine ⟨h,hh,fun b hb => ?_⟩
  rw [cutoff_iff hd]
  refine ⟨fun h ρ hs ha hi τ hw hτ _ _ _ _ => h ρ hs ha hi τ hw hτ,?_⟩
  intro hn ρ hs ha hi τ hw hτ
  have ht := hw.1.1.1
  obtain ⟨i,hhot,_⟩ := hw.2
  have hδ := Chord.hottest_min hd hs (Chord.dominant_max hs hhot)
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  have := hs.prob
  obtain ⟨hv,he⟩ := E.velocity_solution hs hd
  apply (walk_iff E hd hs ht _).mp
  by_contra! hx
  have hearly : τ ≤ b → diffusivity ρ i < f τ*τ := by
    intro h'
    by_contra! h''
    have hm : ∀ k, f τ*τ ≤ diffusivity (E.pathLaw ρ 0) k := by
      rw [he]
      exact fun k => h''.trans (hδ.2.2 k)
    exact hx.not_ge (hu (show τ ∈ Ioc 0 h from ⟨ht,h'.trans hb.2⟩) _ hv hm)
  have hp : (d:ℝ)+1 < priced hd hs τ i :=
    hx.trans_le (mul_le_mul_of_nonneg_left (chord_price_min hv he hs ht hδ)
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))))
  exact hx.not_ge ((walk_iff E hd hs ht _).mpr (hn ρ hs ha hi τ hw hτ i hhot hearly hp))

#print axioms cutoff

end Thin

end
end Landau.Sharp
