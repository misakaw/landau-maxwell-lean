module
public import Sharp.LogSupport29Axis
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace LogSupport
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
variable {k i : Fin d} {n m : ℕ} {c t : ℝ} {x : Space d}
    {μ ν : Measure (Space d)} {f g p u : Space d → ℝ} {F : ℝ → Space d → ℝ}
open Landau.Velocity.LocalLimit
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → Space d}
    {a b W Z : Ω → ℝ} {U : Space d → Space d} {A K : ℝ}

variable (h : Axis μ ν k A K U f p)
include h

theorem Axis.parts_nonneg (hm : Chime.Moments ν) (hg : Poly n g) (hn : ∀ x, 0 ≤ g x) :
    (∫ y, p y*g y ∂ν) = -(∫ y, D k g y ∂ν) := by
  let B := ∫ y, g y ∂ν
  let C := ∫ y, p y*g y ∂ν
  have hm₀ : IsLocalMin (fun t : ℝ => (∫ y, g (y-t • e k) ∂ν) -
      (B+t*C-t^2*K*B)) 0 := by
    refine Eventually.of_forall fun t => ?_
    change (∫ y, g (y-(0:ℝ) • e k) ∂ν) - (B+0*C-0^2*K*B) ≤ _
    simp only [zero_smul,sub_zero,zero_mul,add_zero,zero_pow (by decide : 2 ≠ 0)]
    exact (show (∫ y, g y ∂ν) - B = 0 from sub_self _).le.trans
      (sub_nonneg.mpr (h.translate hm hg hn t))
  have hi := hasDerivAt_id' (0:ℝ)
  have hd := ((hi.mul_const C).const_add B).sub (((hi.pow 2).mul_const K).mul_const B)
  have he := hm₀.hasDerivAt_eq_zero ((derivative hm k hg).sub hd)
  change C = _
  norm_num at he
  linarith only [he]

theorem Axis.score (hm : Chime.Moments ν) : Pearl.Score ν k p := by
  refine ⟨h.mem,?_⟩
  intro n g hg
  let u := fun x => g x*g x+1
  have hu : Poly (n+n) u := (hg.mul hg).add (.const _ 1)
  have hu₀ : ∀ x, 0 ≤ u x := fun x => by unfold u; nlinarith [sq_nonneg (g x)]
  have h₁ := h.parts_nonneg hm hu hu₀
  have h₂ := h.parts_nonneg hm (hu.add (hg.mono (by omega))) (fun x => by
    unfold u
    nlinarith [sq_nonneg (g x+1/2)])
  have hp : Integrable (fun y => p y*u y) ν := h.mem.integrable_mul (Lyre.poly_lp hm hu)
  have hq : Integrable (fun y => p y*g y) ν := h.mem.integrable_mul (Lyre.poly_lp hm hg)
  simp only [mul_add,D_add _ _ hu.smooth hg.smooth] at h₂
  rw [integral_add hp hq,integral_add (hm (hu.dx k)) (hm (hg.dx k))] at h₂
  linarith only [h₁,h₂]

#print axioms Axis.score

end LogSupport
end
end Landau.Sharp
