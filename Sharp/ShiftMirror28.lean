module
public import Sharp.ShiftFrame28
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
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

def orient (j i : Fin d) : ℝ := if i = j then 1 else -1
def mirror (j : Fin d) (x : Space d) : Space d := fun i => orient j i * x i

theorem orient_sq (i : Fin d) : orient j i * orient j i = 1 := by
  unfold orient
  split <;> norm_num

theorem mirror_cont : Continuous (mirror j) := by unfold mirror; fun_prop

theorem mirror_invol : Function.Involutive (mirror j) := by
  intro x
  ext i
  simp only [mirror,← mul_assoc,orient_sq,one_mul]

def mirrorEquiv (j : Fin d) : Space d ≃ᵐ Space d where
  toFun := mirror j
  invFun := mirror j
  left_inv := mirror_invol j
  right_inv := mirror_invol j
  measurable_toFun := (mirror_cont j).measurable
  measurable_invFun := (mirror_cont j).measurable

theorem mirror_smul (c : ℝ) (x : Space d) :
    mirror j (c • x) = c • mirror j x := by
  ext i
  simp only [mirror,Pi.smul_apply,smul_eq_mul]
  ring

theorem mirror_add (x y : Space d) :
    mirror j (x+y) = mirror j x + mirror j y := by
  ext i
  simp [mirror,mul_add]

theorem mirror_sub (x y : Space d) :
    mirror j (x-y) = mirror j x - mirror j y := by
  ext i
  simp [mirror,mul_sub]

theorem mirror_iso (x y : Space d) :
    r2 (mirror j x - mirror j y) = r2 (x-y) := by
  rw [← mirror_sub,r2,r2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mirror,mul_pow,show orient j i ^ 2 = 1 by rw [sq,orient_sq],one_mul]

theorem mirror_volume : MeasurePreserving (mirror j) volume volume := by
  apply volume_preserving_pi (f := fun (i : Fin d) (r : ℝ) => orient j i * r)
  intro i
  have hn : orient j i ≠ 0 := by unfold orient; split <;> norm_num
  have he : |(orient j i)⁻¹| = 1 := by unfold orient; split <;> norm_num
  refine ⟨by fun_prop,?_⟩
  rw [Real.map_volume_mul_left hn,he,ENNReal.ofReal_one,one_smul]

theorem mirror_basis (i : Fin d) : mirror j (e i) = orient j i • e i := by
  ext k
  by_cases he : i=k
  · subst k
    rfl
  simp [e,mirror,he]

theorem mirror_axis (a : ℝ) : mirror j (a • e j) = a • e j := by
  simp [mirror_smul,mirror_basis,orient]

theorem mirror_transverse {v : Space d} (hv : v j = 0) : mirror j v = -v := by
  ext i
  by_cases hi : i=j
  · subst i
    simp [mirror,hv]
  simp [mirror,orient,hi]

#print axioms mirror_volume

end Shift

end
end Landau.Sharp
