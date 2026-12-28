module
public import Sharp.ShiftMirror28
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


variable (j : Fin d)
variable {M : ℝ → Fin d → ℝ} (hM : ∀ i, Continuous (fun s => M s i))

theorem mirror_spin (i k : Fin d) (x : Space d) :
    mirror j (spinVec i k x) =
      (orient j i*orient j k) • spinVec i k (mirror j x) := by
  rw [spinVec,spinVec,mirror_sub,mirror_smul,mirror_smul,mirror_basis,mirror_basis]
  simp only [smul_sub,smul_smul,mirror]
  have h₁ : orient j i * orient j k * (orient j i * x i) = x i * orient j k := by
    calc
      _ = (orient j i * orient j i) * (x i * orient j k) := by ring
      _ = _ := by rw [orient_sq,one_mul]
  have h₂ : orient j i * orient j k * (orient j k * x k) = x k * orient j i := by
    calc
      _ = (orient j k * orient j k) * (x k * orient j i) := by ring
      _ = _ := by rw [orient_sq,one_mul]
  rw [h₁,h₂]

theorem mirror_noise (M : ℝ → Fin d → ℝ) (a : Channel d) (t : ℝ) (x : Space d) :
    mirror j (maxwellNoise M a t x) = maxwellNoise M a t (mirror j x) ∨
    mirror j (maxwellNoise M a t x) = - maxwellNoise M a t (mirror j x) := by
  rcases a with i|⟨i,k⟩
  · simp only [maxwellNoise,mirror_smul,mirror_basis]
    by_cases hi : i=j <;> simp [orient,hi]
  simp only [maxwellNoise,mirror_smul,mirror_spin]
  by_cases hi : i=j <;> by_cases hk : k=j <;> simp [orient,hi,hk]

/-- Each channel either preserves or exchanges the positive and negative
increments, including in degenerate directions. -/
theorem mirror_average (δ t : ℝ) (f : Space d → ℝ) (x : Space d) :
    (maxwellSystem M hM).average δ t (f ∘ mirror j) x =
      (maxwellSystem M hM).average δ t f (mirror j x) := by
  rw [System.average,System.average,uniform_pair,uniform_pair]
  refine congrArg uniform (funext fun a => ?_)
  simp only [Function.comp_apply,System.jump,maxwellSystem,Walk.move,Bool.false_eq_true,
    ite_false,ite_true,mirror_add,mirror_sub,mirror_smul]
  rcases mirror_noise j M a t x with h|h
  · rw [h]
  rw [h,smul_neg,← sub_eq_add_neg,sub_neg_eq_add,add_comm]

#print axioms mirror_average

end Shift

end
end Landau.Sharp
