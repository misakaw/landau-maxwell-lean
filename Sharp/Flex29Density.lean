module
public import Sharp.Flex29Data
public import Landau.Similarity
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Flex
variable {d : ℕ}

theorem normal_pos {P : Mat d} (hP : P.PosDef) (Y X : Space d) :
    0 < normal P Y X := by
  have hdet : 0 < P.det := hP.det_pos
  have hg : 0 < gauss 1 (0 : Space d) := gauss_pos (x := (0 : Space d)) (by norm_num)
  unfold normal
  positivity

theorem normal_smooth (P : Mat d) (Y : Space d) :
    ContDiff ℝ ∞ (fun X : Space d => normal P Y X) := by
  unfold normal vdot Matrix.mulVec dotProduct
  fun_prop

def Dcoord (f : Space d → ℝ) (i : Fin d) (X : Space d) : ℝ :=
  deriv (fun s : ℝ => f (X + s • e i)) 0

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

private theorem vdot_scale_both (a : ℝ) (x y : Space d) :
    vdot (a • x) (a • y) = a^2 * vdot x y := by
  simp only [vdot, Pi.smul_apply, smul_eq_mul]
  calc
    (∑ j, a * x j * (a * y j)) = ∑ j, a^2 * (x j * y j) := by
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = a^2 * ∑ j, x j * y j := by rw [Finset.mul_sum]

theorem normal_partial {P : Mat d} (hP : P.PosDef) (Y X : Space d) (i : Fin d) :
    Dcoord (normal P Y) i X = -(score P Y X i) * normal P Y X := by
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
  have hqfun : (fun s : ℝ => vdot (X+s • e i-Y) (A *ᵥ (X+s • e i-Y))) =
      fun s => b+s*(2*c)+s^2*a := funext hq
  have hqderiv : HasDerivAt
      (fun s : ℝ => vdot (X+s • e i-Y) (A *ᵥ (X+s • e i-Y))) (2*c) 0 := by
    rw [hqfun]
    have hid : HasDerivAt (fun s : ℝ => s) 1 0 := hasDerivAt_id 0
    have hsquare : HasDerivAt (fun s : ℝ => s^2) 0 0 := by
      convert hid.mul hid using 1
      · funext s
        simp [pow_two]
      · simp
    convert (hasDerivAt_const 0 b).add (hid.mul_const (2*c)) |>.add
      (hsquare.mul_const a) using 1
    norm_num
  have hqzero : vdot (X+(0:ℝ) • e i-Y) (A *ᵥ (X+(0:ℝ) • e i-Y)) = b := by
    simpa [b] using hq 0
  have hexpArg : HasDerivAt
      (fun s : ℝ => -(vdot (X+s • e i-Y) (A *ᵥ (X+s • e i-Y)))/2) (-c) 0 := by
    convert hqderiv.neg.div_const 2 using 1
    ring
  have hexpOuter := Real.hasDerivAt_exp
    (-(vdot (X+(0:ℝ) • e i-Y) (A *ᵥ (X+(0:ℝ) • e i-Y)))/2)
  have hexpRaw := hexpOuter.comp 0 hexpArg
  have hexp : HasDerivAt
      (fun s : ℝ => Real.exp (-(vdot (X+s • e i-Y) (A *ᵥ (X+s • e i-Y)))/2))
      (Real.exp (-b/2) * (-c)) 0 := by
    convert hexpRaw using 1
    · rfl
    · rw [hqzero]
  have hconst : HasDerivAt
      (fun s : ℝ => gauss 1 (0 : Space d) / Real.sqrt P.det *
        Real.exp (-(vdot (X+s • e i-Y) (A *ᵥ (X+s • e i-Y)))/2))
      (gauss 1 (0 : Space d) / Real.sqrt P.det * Real.exp (-b/2) * (-c)) 0 := by
    convert hexp.const_mul (gauss 1 (0 : Space d) / Real.sqrt P.det) using 1
    ring
  have hnormal : (fun s : ℝ => normal P Y (X+s • e i)) =
      fun s => gauss 1 (0 : Space d) / Real.sqrt P.det *
        Real.exp (-(vdot (X+s • e i-Y) (A *ᵥ (X+s • e i-Y)))/2) := by
    funext s
    simp [normal, A]
  have hnormalEvent : (fun s : ℝ => normal P Y (X+s • e i)) =ᶠ[nhds 0]
      (fun s => gauss 1 (0 : Space d) / Real.sqrt P.det *
        Real.exp (-(vdot (X+s • e i-Y) (A *ᵥ (X+s • e i-Y)))/2)) :=
    Filter.Eventually.of_forall fun s => congrFun hnormal s
  have hderiv := (hconst.congr_of_eventuallyEq hnormalEvent).deriv
  unfold Dcoord
  rw [hderiv]
  simp [normal, score, A, z, b, c, vdot_basis_left]
  ring

#print axioms normal_pos
#print axioms normal_smooth
#print axioms normal_partial

end Flex
end
end Landau.Sharp
