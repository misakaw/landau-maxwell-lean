module
public import Sharp.Moment29Wick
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

def affine (z : Space d) (A : Mat d) (x : Space d) := z+A *ᵥ x

theorem poly_affine (z : Space d) (A : Mat d) (hf : Poly n f) :
    Poly n (fun y => f (affine z A y)) := by
  have hx (j : Fin d) : Poly 1 (fun y => affine z A y j) :=
    (Poly.const _ (z j)).add (Poly.sum (F:=fun i y => A j i * y i) Finset.univ
      fun i _ => (Poly.variable i).smul _)
  induction hf with
  | const n a => exact Poly.const n a
  | add _ _ ha hb => exact ha.add hb
  | smul a _ ha => exact ha.smul a
  | step _ ha => exact ha.step
  | @coord j n f _ ha =>
    simpa only [Nat.add_comm 1 n] using (hx j).mul ha

theorem affine_D (z : Space d) (A : Mat d) (hf : Poly n f) (j : Fin d) :
    D j (fun x => f (affine z A x)) = fun x => ∑ i, A i j * D i f (affine z A x) := by
  let L := Loom.action (fun i l => A i l)
  have he : ∀ w : Space d, L w = A *ᵥ w := by
    intro w
    rw [show L = Loom.action (fun i l => A i l) from rfl,Loom.action_eq]
    rfl
  funext x
  have h : HasFDerivAt (affine z A) L x := by
    rw [show affine z A = fun w => z + L w by funext w; rw [affine,he] ]
    exact L.hasFDerivAt.const_add z
  have hh := (hf.smooth.differentiable (by simp) (affine z A x)).hasFDerivAt
  change fderiv ℝ (f ∘ affine z A) x (e j) = _
  rw [(hh.comp x h).fderiv,ContinuousLinearMap.comp_apply,he]
  have hx : A *ᵥ e j = ∑ i, A i j • e i := by
    funext i
    simp [Matrix.mulVec,dotProduct,e,Finset.sum_apply]
  rw [hx,map_sum]
  simp only [map_smul,smul_eq_mul,D]

def image (U : Readout d) (z : Space d) (A : Mat d) : Readout d where
  eval f := U.eval (fun x => f (affine z A x))
  add := by
    intro n f g hf hg
    exact U.add (poly_affine z A hf) (poly_affine z A hg)
  mul := by
    intro n f hf r
    exact U.mul (poly_affine z A hf) r

#print axioms poly_affine
#print axioms affine_D

end Moment
end
end Landau.Sharp
