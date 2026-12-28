module
public import Sharp.SmallSelection28
public import Sharp.AtomicWindow
public import Landau.Results
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Small

open Landau.Dynamics

variable [NeZero d] (E : Experiment d) {C c : ℝ}

theorem atomic_upper (hd : 2 ≤ d) (ht : 0 < t) (hs : Standard μ) :
    ScaledD (E.pathLaw μ) t ≤ scaledSupremum d t := by
  have := hs.prob
  have hv := (E.velocity_solution hs hd).1
  exact (fixed_bound_iff hd ht).mp le_rfl _ hv.toNormalizedWeak.toWeak
    (hv.normal 0 le_rfl).normalized

theorem atomic_excess (hd : 2 ≤ d) (ht : 0 < t) (hC : (d:ℝ)+1 < C)
    (hbad : C < scaledSupremum d t) :
    ∃ i : Fin d, ∃ ρ : Measure (Space d), Standard ρ ∧ FewAtoms ρ ∧
      MinDiffusion ρ (diffusivity ρ i) ∧
      diffusivity ρ i/t ∈ Icc 0 (relaxationRate d/2) ∧ C < ScaledD (E.pathLaw ρ) t := by
  have h : ¬ ∀ ξ : Curve d, MomentFlow ξ → ScaledD ξ t ≤ C :=
    fun hx => hbad.not_ge (fixed_moment_bound hd ht hx)
  push Not at h
  obtain ⟨ξ,hξ,hb⟩ := h
  obtain ⟨ρ,hs,ha,_,hx⟩ := atomic_violation E hd hξ ht
    ((show 0 ≤ (d:ℝ)+1 by positivity).trans hC.le) hb
  have := hs.prob
  obtain ⟨hv,he⟩ := E.velocity_solution hs hd
  obtain ⟨i,hi,hr⟩ := offer_alternative hv ht (hC.trans hx)
  rw [he] at hi hr
  exact ⟨i,ρ,hs,ha,hi,hr,hx⟩

/-- A sequence witnessing a strictly positive excess. The number of
atoms is uniformly bounded, but their weights and locations can vary. -/
structure Witness (i : Fin d) (C c : ℝ) (τ : ℕ → ℝ)
    (ρ : ℕ → Measure (Space d)) : Prop where
  times : Tendsto τ atTop (𝓝[>] 0)
  positive : ∀ n, 0 < τ n
  standard : ∀ n, Standard (ρ n)
  few : ∀ n, FewAtoms (ρ n)
  minimum : ∀ n, MinDiffusion (ρ n) (diffusivity (ρ n) i)
  ratio : Tendsto (fun n => diffusivity (ρ n) i / τ n) atTop (𝓝 c)
  excess : ∀ n, C < ScaledD (E.pathLaw (ρ n)) (τ n)

theorem witness_of_frequent (hd : 2 ≤ d) (hC : (d:ℝ)+1 < C)
    (hf : ∃ᶠ t in 𝓝[>] (0:ℝ), C < scaledSupremum d t) :
    ∃ i : Fin d, ∃ c ∈ Icc 0 (relaxationRate d/2), ∃ τ ρ, Witness E i C c τ ρ := by
  let Q := fun (i : Fin d) (t : ℝ) => ∃ ρ : Measure (Space d), Standard ρ ∧ FewAtoms ρ ∧
      MinDiffusion ρ (diffusivity ρ i) ∧
      diffusivity ρ i/t ∈ Icc 0 (relaxationRate d/2) ∧ C < ScaledD (E.pathLaw ρ) t
  have hq : ∃ i, ∃ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ Q i t := by
    by_contra hn
    have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, ¬ (0 < t ∧ Q i t) := by
      rw [eventually_all]
      exact fun i => not_frequently.mp (fun h => hn ⟨i,h⟩)
    apply hf
    filter_upwards [self_mem_nhdsWithin,hu] with t ht h
    intro hh
    obtain ⟨i,hi⟩ := atomic_excess E hd ht hC hh
    exact h i ⟨ht,hi⟩
  obtain ⟨i,hi⟩ := hq
  obtain ⟨τ,hτ,h⟩ := exists_seq_forall_of_frequently hi
  have hp : ∀ n, 0 < τ n := fun n => (h n).1
  have hd' : ∀ n, Q i (τ n) := fun n => (h n).2
  unfold Q at hd'
  choose ρ hs ha hm hr hx using hd'
  obtain ⟨c,hc,φ,hφ,hl⟩ := isCompact_Icc.tendsto_subseq
    (x := fun n => diffusivity (ρ n) i / τ n) hr
  exact ⟨i,c,hc,τ ∘ φ,ρ ∘ φ,hτ.comp hφ.tendsto_atTop,fun n => hp (φ n),
    fun n => hs (φ n),fun n => ha (φ n),fun n => hm (φ n),hl,fun n => hx (φ n)⟩

#print axioms witness_of_frequent

end Small

end
end Landau.Sharp
