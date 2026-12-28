module
public import Sharp.PositiveInformation
public import Sharp.ShiftWork28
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


/-- Squaring Cauchy-Schwarz before composing two probability integrals. -/
theorem pair_square {g S : Ω → ℝ} (hg : MemLp g 2 ρ) (hS : MemLp S 2 ρ) :
    (∫ w, g w * S w ∂ρ)^2 ≤ (∫ w, g w^2 ∂ρ) * (∫ w, S w^2 ∂ρ) := by
  have h := integral_mul_cauchy_schwarz hg hS
  have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
  rwa [sq_abs,mul_pow,Real.sq_sqrt (integral_nonneg fun w => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun w => sq_nonneg _)] at h'

variable [IsProbabilityMeasure ρ] {g S : Ω → ℝ}

theorem affine_square (hg : MemLp g 2 ρ) (a b : ℝ) :
    (∫ w, (a*g w-b)^2 ∂ρ) =
      a^2*(∫ w, g w^2 ∂ρ) - 2*a*b*(∫ w, g w ∂ρ) + b^2 := by
  have h₁ := hg.integrable_sq.const_mul (a^2)
  have h₂ := (hg.integrable (by norm_num)).const_mul (2*a*b)
  rw [show (fun w => (a*g w-b)^2) =
    (fun w => a^2*(g w)^2-2*a*b*g w+b^2) by funext w;ring,
    integral_add (show Integrable (fun w => a^2*(g w)^2-2*a*b*g w) ρ from h₁.sub h₂) (integrable_const _),integral_sub h₁ h₂,
    integral_const_mul,integral_const_mul,integral_const,probReal_univ,one_smul]

/-- Here the measure is the posterior at one observation, g the
velocity of a conditional mean and S a conditional Gaussian score.
The estimate itself works for every probability measure. -/
def fluctuation (ρ : Measure Ω) (g S : Ω → ℝ) (w : Ω) :=
  (∫ y, g y*S y ∂ρ) - g w*(∫ y, S y ∂ρ)

theorem posterior (hg : MemLp g 2 ρ) (hS : MemLp S 2 ρ) :
    (∫ w, (fluctuation ρ g S w)^2 ∂ρ) ≤
      (∫ w, g w^2 ∂ρ)*(∫ w, S w^2 ∂ρ) := by
  let b := ∫ w, S w ∂ρ
  let c := ∫ w, g w*S w ∂ρ
  have hc : MemLp (fun w => S w-b) 2 ρ := hS.sub (memLp_const _)
  have he := pair_square hg hc
  have hx : (∫ w, g w*(S w-b) ∂ρ) = c-(∫ w, g w ∂ρ)*b := by
    simp only [mul_sub]
    rw [integral_sub (show Integrable (fun w => g w*S w) ρ from hg.integrable_mul hS)
      ((hg.integrable (by norm_num)).mul_const _),integral_mul_const]
  have hy : (∫ w, (S w-b)^2 ∂ρ) = (∫ w, S w^2 ∂ρ)-b^2 := by
    simpa only [one_mul,mul_one,one_pow,show ∫ w, S w ∂ρ = b from rfl,
      show ∀ x : ℝ, x-2*b*b+b^2 = x-b^2 by intro x;ring] using affine_square hS 1 b
  rw [hx,hy] at he
  rw [show (fun w => (fluctuation ρ g S w)^2) = (fun w => (b*g w-c)^2) by
    funext w;change (c-g w*b)^2 = _;ring,affine_square hg]
  linarith only [he,sq_nonneg (b*(∫ w, g w ∂ρ))]

#print axioms posterior

end TiltMixed

end
end Landau.Sharp
