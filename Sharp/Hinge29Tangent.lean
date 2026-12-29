module
public import Sharp.Hinge29Heat
public import Sharp.Hinge29Shift
public import Sharp.Flex29Path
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
open Flex (HasMatDerivAt HasPointDerivAt)
variable {p : ℝ → Coefs} {v : Coefs}
theorem split_deriv {f g : ℝ → ℝ} (hf : HasDerivAt f a ξ)
    (hg : HasDerivAt g b ξ) (k i : Fin d) :
    HasDerivAt (fun s => split k (f s) (g s) i) (split k a b i) ξ := by
  by_cases h : i=k
  · simpa only [split,ite_eq_left h] using hf
  simpa only [split,ite_eq_right h] using hg

theorem diag_deriv {f g : ℝ → ℝ} (hf : HasDerivAt f a ξ)
    (hg : HasDerivAt g b ξ) (k : Fin d) :
    HasMatDerivAt (fun s => diag k (f s) (g s)) (diag k a b) ξ := by
  intro i j
  simp only [diag,Matrix.diagonal_apply]
  by_cases h : i=j
  · simp only [ite_eq_left h]; exact split_deriv hf hg _ _
  simp only [ite_eq_right h]
  exact hasDerivAt_const _ _

theorem block_deriv {f g p q r : ℝ → ℝ} (hf : HasDerivAt f a ξ)
    (hg : HasDerivAt g b ξ) (hp : HasDerivAt p c ξ) (hq : HasDerivAt q t ξ)
    (hr : HasDerivAt r h ξ) (k : Fin d) (u : Space d) :
    HasMatDerivAt (fun s => block k u (f s) (g s) (p s) (q s) (r s))
      (block k u a b c t h) ξ := by
  intro i j
  simp only [block,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  exact ((((diag_deriv hf hg k i j).add (hp.mul_const _)).add (hq.mul_const _)).add
    (hr.mul_const _))

def tangent (k : Fin d) (u : Space d) (w v : Coefs) (θ : ℝ) :=
  block k u (θ^2*(v .width*w .bias + w .width*v .bias)) (θ^2*v .expand)
    (θ*v .hot) (-θ*(v .width*w .cold + w .width*v .cold)) (θ^2*v .project)

theorem motion_deriv (hp : ∀ j, HasDerivAt (fun s => p s j) (v j) ξ)
    (k : Fin d) (u : Space d) (θ : ℝ) :
    HasMatDerivAt (fun s => motion k u (p s) θ) (tangent k u (p ξ) v θ) ξ := by
  simp only [motion,tangent,mul_assoc]
  exact block_deriv ((((hp .width).mul (hp .bias)).const_mul (θ^2)).const_add 1)
    (((hp .expand).const_mul (θ^2)).const_add 1) ((hp .hot).const_mul θ)
    (((hp .width).mul (hp .cold)).const_mul (-θ)) ((hp .project).const_mul (θ^2)) _ _

theorem shift_deriv (hp : ∀ j, HasDerivAt (fun s => p s j) (v j) ξ)
    (k : Fin d) (u : Space d) (θ a : ℝ) :
    HasPointDerivAt (fun s => shift k u (p s) θ a) (shift k u v θ a) ξ := by
  intro i
  simp only [shift,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  exact ((((hp .bias).const_mul (θ^2)).mul_const a).mul_const (e k i)).sub
    ((((hp .cold).const_mul θ).mul_const a).mul_const (u i))

theorem deposit_deriv (hp : ∀ j, HasDerivAt (fun s => p s j) (v j) ξ)
    (k : Fin d) (θ : ℝ) :
    HasMatDerivAt (fun s => deposit k (p s) θ) (deposit k v θ) ξ :=
  diag_deriv ((hp .hotHeat).const_mul (θ^2)) ((hp .coldHeat).const_mul (θ^2)) _

#print axioms motion_deriv
#print axioms shift_deriv
#print axioms deposit_deriv

end Hinge
end
end Landau.Sharp
