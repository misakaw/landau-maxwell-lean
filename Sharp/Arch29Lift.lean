module
public import Sharp.Arch29Jet
public import Sharp.Sway29Track
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Arch
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Vista (clock damp cap normFactor chartUnit price Strip)
variable {T t r s u v ξ δ : ℝ} {i : ℕ} {g : Grid T}
open Flex (Mat)
open Sway (Track changeCov changeVec)
open scoped Matrix MatrixOrder
variable {x z L : Space d} {k : Fin d} {Q : Mat d}
variable {n : ℕ} {W H : Fin n → ℝ} {M : Space d}
  {C : ℝ → Fin n → Mat d} {Y : ℝ → Fin n → Space d}

/-- The residual derivatives in the diagonal moving frame.
This construction uses actual derivatives of the supplied finite paths. -/
def lift (W H : Fin n → ℝ) (M : Space d) (C : ℝ → Fin n → Mat d)
    (Y : ℝ → Fin n → Space d) : Track n d where
  w := W
  H := H
  C := C
  Y := Y
  P u i := Matrix.of fun a b =>
    deriv (fun r => C r i a b) u - (M a+M b)*C u i a b
  V u i a := deriv (fun r => Y r i a) u - M a*Y u i a

theorem lift_symm (W H : Fin n → ℝ) (M : Space d) (Y : ℝ → Fin n → Space d)
    (hs : ∀ r i, (C r i).IsSymm) (ξ : ℝ) (i : Fin n) :
    ((lift W H M C Y).P ξ i).IsSymm := by
  ext a b
  have he : (fun r => C r i b a) = (fun r => C r i a b) :=
    funext fun r => (hs r i).apply a b
  simp only [lift,Matrix.transpose_apply,Matrix.of_apply,he,(hs ξ i).apply a b,
    add_comm (M b) (M a)]

theorem lift_smooth (H : Fin n → ℝ) (M : Space d)
    (hp : Sway.Proper W (C ξ)) (hs : ∀ r i, (C r i).IsSymm)
    (hc : ∀ i, Jet (fun r => C r i) ξ)
    (hy : ∀ i a, ContDiffAt ℝ 1 (fun r => Y r i a) ξ) :
    (lift W H M C Y).Smooth M ξ := by
  refine ⟨hp, lift_symm W H M Y hs ξ, ?_, ?_, ?_, ?_⟩
  · intro i a b
    simp only [lift,Sway.boostMat,Matrix.of_apply,sub_add_cancel]
    exact (hc i a b).differentiableAt_one.hasDerivAt
  · intro i a
    simp only [lift,Sway.boostVec,sub_add_cancel]
    exact (hy i a).differentiableAt_one.hasDerivAt
  · intro i a b
    have h := hc i a b
    exact (h.derivWithin (m:=0) le_rfl).continuousAt.sub
      (continuousAt_const.mul h.continuousAt)
  intro i a
  have h := hy i a
  exact (h.derivWithin (m:=0) le_rfl).continuousAt.sub
    (continuousAt_const.mul h.continuousAt)

#print axioms lift_symm
#print axioms lift_smooth

end Arch
end
end Landau.Sharp
