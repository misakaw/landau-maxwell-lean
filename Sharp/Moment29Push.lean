module
public import Sharp.Moment29Image
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Moment
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Recursion (Index State mean cov)
open March (Readout)
open Seed (Wick)
open Flex (Mat)
open scoped Matrix BigOperators
variable {n m : ℕ} {f g : Space d → ℝ} {U : Readout d}
    {A B Q : Mat d} {Y x : Space d} {i j k : Fin d}
variable {z : Space d}

theorem affine_factor (hu : Wick U Y Q) (hf : Poly n f) (z : Space d)
    (A : Mat d) (i : Fin d) :
    U.eval (fun x => affine z A x i * f x) =
      affine z A Y i * U.eval f + ((A*Q) *ᵥ (fun j => U.eval (D j f))) i := by
  have hl : (fun x => affine z A x i * f x) = fun x =>
      z i*f x + ∑ j, A i j * (x j*f x) := by
    funext x
    simp only [affine,Pi.add_apply,Matrix.mulVec,dotProduct,add_mul,Finset.sum_mul,mul_assoc]
  let v := fun j => U.eval (D j f)
  have he : (fun j => U.eval (fun x => x j*f x)) =
      U.eval f • Y + Q *ᵥ v := by
    funext j
    rw [hu.coord hf,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm (U.eval f)]
    rfl
  have hp (j) : Poly (n+1) (fun x => x j*f x) := Poly.coord j hf
  rw [hl,Seed.lin_add U (hf.smul (z i))
    (Poly.sum (F:=fun j x => A i j * (x j*f x)) _ (fun j _ => (hp j).smul _)),
    U.mul hf,Seed.lin_comb U (A i) hp]
  change z i * U.eval f + (A *ᵥ (fun j => U.eval (fun x => x j*f x))) i = _
  rw [he,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_mulVec,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,affine,Pi.add_apply,add_mul,mul_comm (U.eval f),add_assoc]

theorem wick_image (hu : Wick U Y Q) (z : Space d) (A : Mat d) :
    Wick (image U z A) (affine z A Y) (Hinge.carry A Q) := by
  refine ⟨fun c => hu.const c,?_⟩
  intro n f hf i
  let v : Space d := fun j => (image U z A).eval (D j f)
  have he : (fun j => U.eval (D j (fun x => f (affine z A x)))) = Aᵀ *ᵥ v := by
    funext j
    rw [affine_D z A hf,Seed.lin_comb U (fun l => A l j)
      (F:=fun l x => D l f (affine z A x)) (fun l => poly_affine z A (hf.dx l))]
    rfl
  change U.eval (fun x => affine z A x i * f (affine z A x)) = _
  rw [affine_factor hu (poly_affine z A hf) z A i,he,Matrix.mulVec_mulVec]
  rfl

#print axioms affine_factor
#print axioms wick_image

end Moment
end
end Landau.Sharp
