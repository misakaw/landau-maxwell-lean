module
public import Sharp.Sway29BV
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Sway
open Flex AngleMix
variable {d : ℕ}
variable {n : ℕ} {w : Fin n → ℝ}

private theorem vdot_add (x y z w : Space d) :
    vdot (x+y) (z+w) = vdot x z + vdot x w + vdot y z + vdot y w := by
  change (x+y) ⬝ᵥ (z+w) = x ⬝ᵥ z + x ⬝ᵥ w + y ⬝ᵥ z + y ⬝ᵥ w
  simp only [add_dotProduct, dotProduct_add]
  ring

private theorem vdot_scale_left (a : ℝ) (x y : Space d) :
    vdot (a • x) y = a * vdot x y := by
  simp only [vdot, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

private theorem vdot_scale_right (a : ℝ) (x y : Space d) :
    vdot x (a • y) = a * vdot x y := by
  simp only [vdot, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring


theorem axis_ratio {P : Mat d} (hP : P.PosDef) (Y X : Space d) (i : Fin d) (h : ℝ) :
    normal P Y (X+h • e i) =
      normal P Y X * Real.exp (-(h * score P Y X i)-h^2/2*P⁻¹ i i) := by
  let A : Mat d := P⁻¹
  let z : Space d := X-Y
  let b : ℝ := vdot z (A *ᵥ z)
  let c : ℝ := vdot (e i) (A *ᵥ z)
  let a : ℝ := vdot (e i) (A *ᵥ e i)
  have hA : A.IsHermitian := by
    dsimp [A]
    exact hP.inv.isHermitian
  have hcross : vdot z (A *ᵥ e i) = c := by
    change z ⬝ᵥ A *ᵥ (e i) = (e i) ⬝ᵥ A *ᵥ z
    exact hA.isSymm.dotProduct_mulVec_comm
  have hvec (s : ℝ) : X + s • e i - Y = z + s • e i := by
    dsimp [z]
    module
  have hmul (s : ℝ) : A *ᵥ (z + s • e i) = A *ᵥ z + s • (A *ᵥ e i) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  have hq (s : ℝ) :
      vdot (X+s • e i-Y) (A *ᵥ (X+s • e i-Y)) = b + s*(2*c) + s^2*a := by
    rw [hvec, hmul]
    simp only [vdot_add]
    simp only [vdot_scale_left, vdot_scale_right, b, c, a]
    rw [hcross]
    ring

  have hc : c = score P Y X i := by unfold c; rw [vdot_basis_left]; rfl
  have ha : a = P⁻¹ i i := by
    dsimp [a,A]
    rw [vdot_basis_left]
    simp [Matrix.mulVec,dotProduct,e]
  rw [normal,normal,mul_assoc,← Real.exp_add,hq h,ha,hc]
  congr 2
  unfold b z A
  ring

theorem axis_tangent {P : Mat d} (hP : P.PosDef) (Y X : Space d) (i : Fin d)
    (h : ℝ) {c : ℝ} (hc : P⁻¹ i i ≤ c) :
    normal P Y X + h*(-(score P Y X i * normal P Y X)) - c*h^2/2*normal P Y X ≤
    normal P Y (X+h • e i) := by
  rw [axis_ratio hP]
  have hn := (normal_pos hP Y X).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hn)
  linarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg h) hn)]

#print axioms axis_ratio
#print axioms axis_tangent

end Sway
end
end Landau.Sharp
