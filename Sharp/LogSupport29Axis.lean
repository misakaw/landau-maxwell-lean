module
public import Sharp.LogSupport29Source
public import Sharp.LogSupport29Jet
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

/-- A global lower supporting parabola for the logarithm of a density
along a single axis. The observable U may change its units. -/
structure Axis (μ ν : Measure (Space d)) (k : Fin d) (A K : ℝ)
    (U : Space d → Space d) (f p : Space d → ℝ) : Prop where
  source : Source μ f
  image : MeasurePreserving U μ ν
  moves : ∀ x t, U (x+(A*t) • e k) = U x + t • e k
  mem : MemLp p 2 ν
  lower : ∀ x t, Real.log (f x) + t*p (U x) - t^2*K ≤ Real.log (f (x+(A*t) • e k))

variable (h : Axis μ ν k A K U f p)
include h

theorem Axis.support (x : Space d) (t : ℝ) :
    f x * (1+t*p (U x)-t^2*K) ≤ f (x+(A*t) • e k) := by
  have h₀ := h.source.pos x
  have h₁ := h.source.pos (x+(A*t) • e k)
  have hm := Real.log_le_sub_one_of_pos (div_pos h₁ h₀)
  rw [Real.log_div h₁.ne' h₀.ne'] at hm
  rw [mul_comm,← le_div_iff₀ h₀]
  linarith only [h.lower x t,hm]

theorem Axis.transport (hm : Chime.Moments ν) (hg : Poly n g) (t : ℝ) :
    Integrable (fun x => f (x+(A*t) • e k)*g (U x)) ∧
      (∫ x, f (x+(A*t) • e k)*g (U x)) = (∫ y, g (y-t • e k) ∂ν) := by
  have hp := hm ((shift_jet k hg).poly t).choose_spec
  let H x := f x*g (U x-t • e k)
  have hi : Integrable H :=
    (h.source.iff _).mp (h.image.integrable_comp_of_integrable hp)
  have he : (fun x => f (x+(A*t) • e k)*g (U x)) = H ∘ (fun x => x+(A*t) • e k) := by
    funext x
    simp only [Function.comp_apply,H,h.moves,add_sub_cancel_right]
  rw [he]
  refine ⟨(measurePreserving_add_right volume _).integrable_comp_of_integrable hi,?_⟩
  change (∫ x, H (x+(A*t) • e k)) = _
  rw [integral_add_right_eq_self]
  exact (h.source.integral (fun x => g (U x-t • e k))).symm.trans (pull h.image hp)

theorem Axis.translate (hm : Chime.Moments ν) (hg : Poly n g) (hn : ∀ x, 0 ≤ g x) (t : ℝ) :
    (∫ y, g y ∂ν)+t*(∫ y, p y*g y ∂ν)-t^2*K*(∫ y, g y ∂ν) ≤
      ∫ y, g (y-t • e k) ∂ν := by
  let Q := fun y => g y + t*(p y*g y)-t^2*K*g y
  have hpg : Integrable (fun y => p y*g y) ν := h.mem.integrable_mul (Lyre.poly_lp hm hg)
  have hi : Integrable Q ν :=
    ((hm hg).add (hpg.const_mul t)).sub ((hm hg).const_mul (t^2*K))
  have he : (∫ y, Q y ∂ν) = (∫ y, g y ∂ν)+t*(∫ y, p y*g y ∂ν)-t^2*K*(∫ y, g y ∂ν) := by
    unfold Q
    have hh : Integrable (fun y => g y+t*(p y*g y)) ν := (hm hg).add (hpg.const_mul t)
    rw [integral_sub hh ((hm hg).const_mul (t^2*K)),
      integral_add (hm hg) (hpg.const_mul t),integral_const_mul,integral_const_mul]
  obtain ⟨hr,hu⟩ := h.transport hm hg t
  rw [← he,← pull h.image hi,h.source.integral,← hu]
  refine integral_mono ((h.source.iff _).mp (h.image.integrable_comp_of_integrable hi)) hr ?_
  intro x
  change f x*Q (U x) ≤ _
  unfold Q
  linarith only [mul_le_mul_of_nonneg_right (h.support x t) (hn (U x))]

#print axioms Axis.translate

end LogSupport
end
end Landau.Sharp
