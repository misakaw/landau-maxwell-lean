module
public import Sharp.ShiftBounded28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Shift

open Landau.Dynamics Landau.Velocity.Atom


variable {K : ℝ} {j : Fin d} {P : Fin d → Measure (Space d) → ℝ → Prop}

/-- An eventually uniform conclusion on a bounded range of scaled
diffusivity. Neither the initial law nor its minimizing axis is fixed. -/
theorem of_sequential
    (hl : ∀ (j : Fin d) (ρ : ℕ → Measure (Space d)) (τ : ℕ → ℝ) (c : ℝ),
      (∀ n, Standard (ρ n)) →
      (∀ n, MinDiffusion (ρ n) (diffusivity (ρ n) j)) →
      Tendsto τ atTop (𝓝[>] 0) →
      Tendsto (fun n => diffusivity (ρ n) j / τ n) atTop (𝓝 c) → 0 ≤ c →
      ∀ᶠ n in atTop, P j (ρ n) (τ n)) (K : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j : Fin d, ∀ μ : Measure (Space d), Standard μ →
      MinDiffusion μ (diffusivity μ j) → diffusivity μ j/t ≤ K → P j μ t := by
  rw [eventually_all]
  intro j
  by_contra hn
  have hf : ∃ᶠ t in 𝓝[>] (0:ℝ), ∃ μ : Measure (Space d), Standard μ ∧
      MinDiffusion μ (diffusivity μ j) ∧ diffusivity μ j/t ≤ K ∧ ¬ P j μ t := by
    simpa only [Filter.Frequently,not_exists,not_and,not_not] using hn
  obtain ⟨τ,ht,hv⟩ := exists_seq_forall_of_frequently
    (hf.and_eventually (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioi (0:ℝ)))
  choose ρ hs hm hk he using fun n => (hv n).1
  have hb (n : ℕ) : diffusivity (ρ n) j / τ n ∈ Icc (0:ℝ) K :=
    ⟨div_nonneg (hm n).1 (le_of_lt (hv n).2),hk n⟩
  obtain ⟨c,hc,φ,hφ,hp⟩ :=
    isCompact_Icc.tendsto_subseq (x := fun n => diffusivity (ρ n) j / τ n) hb
  obtain ⟨n,hn⟩ := (hl j (ρ ∘ φ) (τ ∘ φ) c (fun n => hs (φ n))
    (fun n => hm (φ n)) (ht.comp hφ.tendsto_atTop) hp hc.1).exists
  exact he (φ n) hn

#print axioms of_sequential

end Shift

end
end Landau.Sharp
