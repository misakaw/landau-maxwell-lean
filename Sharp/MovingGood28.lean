module
public import Sharp.MovingData28
public import Sharp.MovingStrong28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Moving

open Landau.Velocity.Atom

variable {j i k : Fin d} {v w : Space d}


/-- A common bound for the total variation in every coordinate. -/
def Good (μ : Measure (Space d)) : Prop :=
  ∃ f : Space d → ℝ, μ = densityMeasure f ∧ BVBound f 3

theorem good_along {ρ : ℕ → Measure (Space d)} (hg : ∀ᶠ n in atTop, Good (ρ n)) :
    ∃ F : ℕ → Space d → ℝ, ∀ᶠ n in atTop, ρ n = densityMeasure (F n) ∧ BVBound (F n) 3 := by
  have h : ∀ n, ∃ f, Good (ρ n) → ρ n = densityMeasure f ∧ BVBound f 3 := by
    intro n
    by_cases hn : Good (ρ n)
    · obtain ⟨f,hf⟩ := hn
      exact ⟨f,fun _ => hf⟩
    exact ⟨0,fun h => (hn h).elim⟩
  choose F hF using h
  exact ⟨F,hg.mono hF⟩

variable [NeZero d] {τ : ℕ → ℝ} {V : ℕ → Space d} {ρ : ℕ → Measure (Space d)} {c : ℝ}

theorem continuous_H (hd : 2 ≤ d) (hs : ∀ᶠ n in atTop, Standard (ρ n))
    (ht : Tendsto τ atTop (𝓝[>] 0))
    (hc : Tendsto (fun n => diffusivity (ρ n) j / τ n) atTop (𝓝 c))
    (hv : Tendsto V atTop (𝓝 v))
    (hg : ∀ᶠ n in atTop, Good (output j (τ n) (ρ n) (V n))) :
    Density (canonicalDensity (tangent j c v)) ∧
      tangent j c v = densityMeasure (canonicalDensity (tangent j c v)) ∧
      Integrable (entropyIntegrand (canonicalDensity (tangent j c v))) ∧
      Tendsto (fun n => H (output j (τ n) (ρ n) (V n))) atTop (𝓝 (H (tangent j c v))) := by
  obtain ⟨F,hF⟩ := good_along hg
  obtain ⟨M,hm⟩ := output_moments hd hs ht hc hv
  exact strong_H hd (fun _ hφ hk => output_limit hd hs ht hc hv hφ hk)
    hF (Eventually.of_forall hm)

#print axioms continuous_H

end Moving

end
end Landau.Sharp
