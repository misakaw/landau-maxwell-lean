module
public import Sharp.Arc28Integration
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


open AngleMix

namespace Fields

variable {F G : Point2 → ℝ} {k : ℕ}

def difference (F : Point2 → ℝ) (j : Fin 2) (X : Point2) :=
  (F (X+e j)-F (X-e j))/2

structure Linear (F : Point2 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ F
  bound : HasPolynomialGrowth F 1
  plus : ∀ j X, F (X+e j) = F X+D j F X
  minus : ∀ j X, F (X-e j) = F X-D j F X

structure Quadratic (F : Point2 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ F
  bound : HasPolynomialGrowth F 2
  deriv : ∀ j X, D j F X = difference F j X

theorem Linear.constant (a : ℝ) : Linear (fun _ => a) := by
  refine ⟨contDiff_const, HasPolynomialGrowth.constant _ _,?_,?_⟩ <;>
    intro j X <;> rw [D_const] <;> ring

theorem Linear.coord (i : Fin 2) : Linear (fun X => X i) := by
  refine ⟨contDiff_apply ℝ (fun _ : Fin 2 => ℝ) i,⟨1,by norm_num,fun X => ?_⟩,?_,?_⟩
  · simpa only [Real.norm_eq_abs,pow_one,one_mul] using coord_bound i X
  · intro j X
    rw [D_coord]
    rfl
  · intro j X
    rw [D_coord]
    rfl

theorem Linear.add (hf : Linear F) (hg : Linear G) : Linear (fun X => F X+G X) := by
  refine ⟨hf.smooth.add hg.smooth,hf.bound.add hg.bound,?_,?_⟩ <;> intro j X
  · rw [D_add j X hf.smooth hg.smooth,hf.plus,hg.plus]
    ring
  rw [D_add j X hf.smooth hg.smooth,hf.minus,hg.minus]
  ring

theorem Linear.scale (hf : Linear F) (a : ℝ) : Linear (fun X => a*F X) := by
  refine ⟨contDiff_const.mul hf.smooth,hf.bound.const_mul a,?_,?_⟩ <;> intro j X
  · rw [D_mul j X contDiff_const hf.smooth,D_const,hf.plus]
    ring
  rw [D_mul j X contDiff_const hf.smooth,D_const,hf.minus]
  ring

theorem Linear.shift (i : Fin 2) (a : ℝ) : Linear (fun X => X i-a) := by
  simpa only [sub_eq_add_neg] using (coord i).add (constant (-a))

theorem Linear.mul (hf : Linear F) (hg : Linear G) : Quadratic (fun X => F X*G X) := by
  refine ⟨hf.smooth.mul hg.smooth,hf.bound.mul hg.bound,fun j X => ?_⟩
  rw [D_mul j X hf.smooth hg.smooth,difference,hf.plus,hg.plus,hf.minus,hg.minus]
  ring

theorem Linear.sq (hf : Linear F) : Quadratic (fun X => F X^2) := by
  simpa only [pow_two] using hf.mul hf

theorem Linear.quad (hf : Linear F) : Quadratic F := by
  simpa only [one_mul] using (constant 1).mul hf

theorem Quadratic.add (hf : Quadratic F) (hg : Quadratic G) :
    Quadratic (fun X => F X+G X) := by
  refine ⟨hf.smooth.add hg.smooth,hf.bound.add hg.bound,fun j X => ?_⟩
  rw [D_add j X hf.smooth hg.smooth,hf.deriv,hg.deriv]
  unfold difference
  ring

theorem Quadratic.scale (hf : Quadratic F) (a : ℝ) : Quadratic (fun X => a*F X) := by
  refine ⟨contDiff_const.mul hf.smooth,hf.bound.const_mul a,fun j X => ?_⟩
  rw [D_mul j X contDiff_const hf.smooth,D_const,hf.deriv]
  unfold difference
  ring

theorem Quadratic.sub (hf : Quadratic F) (hg : Quadratic G) :
    Quadratic (fun X => F X-G X) := by
  simpa only [sub_eq_add_neg,neg_one_mul] using hf.add (hg.scale (-1))

theorem Quadratic.half (hf : Quadratic F) : Quadratic (fun X => F X/2) := by
  simpa only [div_eq_inv_mul] using hf.scale (2⁻¹)

#print axioms Linear.mul
#print axioms Quadratic.half

end Fields

end Arc

end
end Landau.Sharp
