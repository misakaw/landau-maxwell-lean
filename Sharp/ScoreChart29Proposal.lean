module
public import Sharp.ScoreChart29Units
public import Sharp.PinForm29Spread
public import Sharp.PinForm29Fiber
public import Sharp.PinForm29Lift
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace ScoreChart
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open ShadowLaw (unscale coldScale hotScale coldScale_pos hotScale_pos input)
open Tangent (side)
open scoped Matrix BigOperators NNReal
variable {q : ℕ} {k i : Fin (q+1)} {x v y : Space (q+1)}
  {z w : Space q} {a b c l s t : ℝ}

variable {S j D B : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] (E : PinForm.Ensemble Ω q)
  {m : ℝ≥0} {σ : ℝ → ℝ → Measure ℝ} {ν : Measure (Space (q+1))}
  {g : Space q → ℝ} {u h Y : Space q} {R : ℝ}
open PinForm (variance guarded slope)

/-- Component variance depending only on the observed cold vector.
The lower truncation keeps it admissible even when the scalar estimate
of the unknown cross term is negative. -/
def proposal (a c R : ℝ) (h : Space q) (g : Space q → ℝ) (Y : Space q) :=
  guarded E c (factor q a • Y) (factor q a • h) (factor q a^2/3 * (R+g Y))

theorem proposal_valid (hc : 0 < c) (a R : ℝ) (h : Space q) (g : Space q → ℝ) (Y : Space q) :
    AxialMix.Valid c (proposal E a c R h g Y) :=
  PinForm.guarded_valid E hc _ _ _

theorem proposal_meas (a c R : ℝ) (h : Space q) (hg : Measurable g) :
    Measurable (Function.uncurry (proposal E a c R h g)) := by
  unfold proposal
  refine PinForm.guarded_meas E ?_ measurable_const ?_ _
  · fun_prop
  exact measurable_const.mul (measurable_const.add hg)

theorem norm_scale (d₀ : ℝ) (u : Space q) :
    r2 (d₀ • u) = d₀^2*r2 u := by
  simp only [r2,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

theorem dot_scale (d₀ : ℝ) (u Y : Space q) :
    (d₀ • u) ⬝ᵥ (d₀ • Y) = d₀^2 * (u ⬝ᵥ Y) := by
  simp only [dotProduct,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem true_form (hr : r2 u = R) (hy : factor q a • u + w = factor q a • Y) (c : ℝ) :
    variance E c (factor q a • u) w =
      guarded E c (factor q a • Y) (factor q a • u) (factor q a^2/3*(R+u ⬝ᵥ Y)) := by
  rw [variance,hy,norm_scale,dot_scale,hr]
  congr 1
  ring

theorem spread (he : PinForm.Centered E) (hr : r2 u = R)
    (hy : factor q a • u + w = factor q a • Y) (c : ℝ) (h : Space q) (g : Space q → ℝ) :
    let V := variance E c (factor q a • u) w
    let W := proposal E a c R h g Y
    Integrable (fun o => (W o-V o)^2) E.law ∧
      (∫ o, (W o-V o)^2 ∂E.law) ≤
        (factor q a^2/3*(u ⬝ᵥ Y-g Y))^2 + 8*(factor q a^2*r2 (u-h))/45 := by
  dsimp only
  rw [true_form E hr hy,proposal]
  refine ⟨(PinForm.spread E he _ _ _ _ _ _).1,?_⟩
  refine (PinForm.spread E he _ _ _ _ _ _).2.trans (le_of_eq ?_)
  rw [← smul_sub,norm_scale]
  ring

#print axioms proposal_meas
#print axioms spread

end ScoreChart
end
end Landau.Sharp
