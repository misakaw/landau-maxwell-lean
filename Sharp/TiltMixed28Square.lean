module
public import Sharp.TiltMixed28Posterior
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace TiltMixed

open Landau.Dynamics Landau.Velocity.Atom

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}


variable [IsProbabilityMeasure ρ] {g S : Ω → ℝ}

theorem jensen (f : Ω → ℝ) (hf : MemLp f 2 ρ) :
    (∫ w, f w ∂ρ)^2 ≤ ∫ w, (f w)^2 ∂ρ := by
  simpa using pair_square hf (memLp_const (1:ℝ))

def squareCost (a : ℝ) (g S : Ω → ℝ) (w : Ω) :=
  a*(g w)^2 + (S w)^2

/-- The square is taken *before* averaging over the observation.
This keeps the mixed fourth moment of the velocity and score. -/
theorem square_bound (hg : MemLp g 2 ρ) (hS : MemLp S 2 ρ) (ha : 0 ≤ a)
    (hf : MemLp (squareCost a g S) 2 ρ) :
    4*a*(∫ w, (fluctuation ρ g S w)^2 ∂ρ) ≤ ∫ w, (squareCost a g S w)^2 ∂ρ := by
  have hm := mul_le_mul_of_nonneg_left (posterior hg hS) (show 0 ≤ 4*a by positivity)
  have he := jensen _ hf
  rw [show (∫ w, squareCost a g S w ∂ρ) =
      a*(∫ w, g w^2 ∂ρ)+(∫ w, S w^2 ∂ρ) by
    unfold squareCost
    rw [integral_add (hg.integrable_sq.const_mul _) hS.integrable_sq,integral_const_mul] ] at he
  linarith only [hm,he,sq_nonneg (a*(∫ w, g w^2 ∂ρ)-(∫ w, S w^2 ∂ρ))]

omit [IsProbabilityMeasure ρ] in
theorem decomposition (a : ℝ)
    (hg : Integrable (fun w => g w^4) ρ) (hS : Integrable (fun w => S w^4) ρ)
    (hc : Integrable (fun w => g w^2*S w^2) ρ) :
    Mean ρ (a^2*(∫ w, g w^4 ∂ρ)+2*a*(∫ w, g w^2*S w^2 ∂ρ)+(∫ w, S w^4 ∂ρ))
      (fun w => (squareCost a g S w)^2) := by
  have hg' : Mean ρ (∫ w, g w^4 ∂ρ) (fun w => g w^4) := ⟨hg,rfl⟩
  have hs' : Mean ρ (∫ w, S w^4 ∂ρ) (fun w => S w^4) := ⟨hS,rfl⟩
  have hc' : Mean ρ (∫ w, g w^2*S w^2 ∂ρ) (fun w => g w^2*S w^2) := ⟨hc,rfl⟩
  exact (((hg'.scale (a^2)).add (hc'.scale (2*a))).add hs').congr fun w => by
    unfold squareCost;ring

theorem moment_bound (hg : MemLp g 2 ρ) (hS : MemLp S 2 ρ) (ha : 0 ≤ a)
    (hg' : Integrable (fun w => g w^4) ρ) (hS' : Integrable (fun w => S w^4) ρ)
    (hc : Integrable (fun w => g w^2*S w^2) ρ) :
    4*a*(∫ w, (fluctuation ρ g S w)^2 ∂ρ) ≤
      a^2*(∫ w, g w^4 ∂ρ)+2*a*(∫ w, g w^2*S w^2 ∂ρ)+(∫ w, S w^4 ∂ρ) := by
  have hm := decomposition a hg' hS' hc
  have hf : MemLp (squareCost a g S) 2 ρ := by
    have h : AEStronglyMeasurable (squareCost a g S) ρ :=
      (hg.aestronglyMeasurable.pow 2).const_mul a |>.add (hS.aestronglyMeasurable.pow 2)
    exact (memLp_two_iff_integrable_sq h).mpr hm.integrable
  exact (square_bound hg hS ha hf).trans_eq hm.value

#print axioms moment_bound

end TiltMixed

end
end Landau.Sharp
