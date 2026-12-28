module
public import Sharp.Early28Reduce
public import Sharp.ThinLine28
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

namespace Early
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T : ℝ}

open Landau.Velocity.Walk

theorem principal (H : Expansion) (k : Fin 3) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ ξ : Curve 3, MomentFlow ξ →
      MinDiffusion (ξ 0) (diffusivity (ξ 0) k) → ScaledD ξ t ≤ 4 := by
  by_contra hbad
  have hf : ∃ᶠ t in 𝓝[>] (0:ℝ), ∃ ξ : Curve 3, MomentFlow ξ ∧
      MinDiffusion (ξ 0) (diffusivity (ξ 0) k) ∧ 4 < ScaledD ξ t := by
    simpa only [Filter.Frequently,not_exists,not_and,not_lt] using hbad
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨τ,hT,hv⟩ := exists_seq_forall_of_frequently (hf.and_eventually (hp.and entropy))
  have hh (n : ℕ) := (hv n).1
  choose γ hγ hk hb using hh
  have ht (n : ℕ) := (hv n).2.1
  have hN := concentration hT ht hγ hk hb
  have hx (n : ℕ) := failure (ht n) (hv n).2.2 (hγ n) (hk n) (hb n)
  choose ρ hρ hδ he using hx
  have hn : Narrow ρ k τ :=
    ⟨hρ,ht,hT,hN.congr' (Eventually.of_forall fun n => by rw [← hδ n])⟩
  obtain ⟨n,h⟩ := (certified H hn).exists
  exact he n h

theorem weak_of_expansion (H : Expansion) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ ξ : Curve 3, Weak ξ → Normalized (ξ 0) → ScaledD ξ t ≤ 4 := by
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [hp,eventually_all.mpr (principal H)] with t ht hs
  intro ξ hv hn
  obtain ⟨ν,k,_,hν,hk,_,_,he⟩ := Thin.axes h3 hv hn
  rw [← he _ ht]
  exact hs k ν hν hk

#print axioms principal
#print axioms weak_of_expansion

end Early

end Dual

end
end Landau.Sharp
