module
public import Sharp.Hinge29Move
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Hinge
variable {d : ℕ}

open Flex (Mat)
open Rim (Orth orbit)
open Matrix (vecMulVec)
open Roll (blade turn unit)
open scoped Matrix
variable {A B O Q : Mat d} {x u z : Space d} {i j k : Fin d}
    {a b c t h s r α : ℝ}
open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Intrinsic
variable {T ξ l θ δ : ℝ}
def offsetVec (k : Fin d) (a S : ℝ) := (a/S) • e k

/-- The translation in the centered affine step. All coefficients
remain finite even when the intrinsic width vanishes. -/
def shift (k : Fin d) (u : Space d) (w : Coefs) (θ a : ℝ) :=
  (θ^2*w .bias*a) • e k - (θ*w .cold*a) • u

theorem motion_axis (hu : u k = 0) (w : Coefs) (θ : ℝ) :
    motion k u w θ *ᵥ e k =
      (1+θ^2*w .width*w .bias) • e k + (-θ*w .width*w .cold) • u := by
  have he : u ⬝ᵥ e k = 0 := by rw [dotProduct_comm,Roll.basis_dot,hu]
  funext i
  rw [motion,block_mulVec,he]
  by_cases hi : i=k
  · subst i
    simp [e,hu,split]
  simp [e,split,Ne.symm hi]

theorem shift_eq (hu : u k = 0) {w : Coefs} (hw : w .width ≠ 0) (θ a : ℝ) :
    motion k u w θ *ᵥ offsetVec k a (w .width) =
      offsetVec k a (w .width) + shift k u w θ a := by
  rw [offsetVec,Matrix.mulVec_smul,motion_axis hu,shift]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

def evolve (M : ℕ → Mat d) (b : ℕ → Space d) (z : Space d) : ℕ → Space d
  | 0 => z
  | n+1 => M n *ᵥ evolve M b z n + b n

theorem recenter {M : ℕ → Mat d} {b : ℕ → Space d} {N : ℕ}
    (hs : ∀ i < N, M i *ᵥ x = x + b i) (z : Space d) :
    orbit M N *ᵥ (z+x) = evolve M b z N + x := by
  induction N with
  | zero => rw [orbit,Matrix.one_mulVec,evolve]
  | succ i ih =>
    rw [orbit,← Matrix.mulVec_mulVec,ih (fun j hj => hs j (Nat.lt_succ_of_lt hj)),
      Matrix.mulVec_add,hs i (Nat.lt_succ_self i),evolve]
    abel

#print axioms shift_eq
#print axioms recenter

end Hinge
end
end Landau.Sharp
