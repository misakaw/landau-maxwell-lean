module
public import Sharp.Keel29Tag
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Keel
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
open Branch (Mesh)
open Rim (Orth orbit later)
open Trace29 (pathHeatStep pathDriftStep rotatedFamily physicalStepVariance)
variable {m : Mesh d T} {w : m.Words}
open Arch (amount time start output point spread subtract scaleAt)
variable {ι : Type*} [Fintype ι] {J : Cloud ι d} {M : Space d} {ε η : ℝ}

def sq (A : Mat d) (v : Space d) := vdot v (A *ᵥ v)

theorem sq_sum (A : Mat d) (v : Fin d → Space d) (x : Space d) :
    sq A (∑ b, x b • v b) =
      ∑ a, ∑ b, (x a*x b)*vdot (v a) (A *ᵥ v b) := by
  change (∑ b, x b • v b) ⬝ᵥ (A *ᵥ (∑ b, x b • v b)) = _
  simp only [Matrix.mulVec_sum,Matrix.mulVec_smul,sum_dotProduct,dotProduct_sum,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  change x b * (x a * vdot (v a) (A *ᵥ v b)) = _
  ring

theorem pair (J : Cloud ι d) (a b : Fin d) :
    ∑ i, J.p i*(J.z i a*J.z i b) = rawMoment J.start a b :=
  (J.integral_start (fun x => x a*x b)).symm

theorem quadratic (hs : Standard J.start) (A : Mat d) (v : Fin d → Space d) :
    (∑ i, J.p i*sq A (∑ b, J.z i b • v b)) =
      ∑ b, Velocity.diagonal J.start b*sq A (v b) := by
  simp only [sq_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  have hm (b : Fin d) : (∑ i, J.p i*(J.z i a*J.z i b*vdot (v a) (A *ᵥ v b))) =
      rawMoment J.start a b*vdot (v a) (A *ᵥ v b) := by
    rw [← pair,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  simp_rw [hm]
  rw [Finset.sum_eq_single a]
  · rfl
  · intro b _ hb
    rw [hs.diagonalized a b (Ne.symm hb),zero_mul]
  simp

theorem velocity_sum (hs : Standard J.start) (hd : 4 ≤ d) (hT : 0 < T)
    (hg : Flux.increasing m.grid) (hξ : ξ ∈ Ioo (0:ℝ) 1) (hδ : δ ∈ Icc 0 (scale T))
    (k : Fin d) (w : m.Words) (M : Space d) (A : Mat d) :
    (∑ i, J.p i*sq A (velocity m k w δ ξ M (J.z i))) =
      ∑ b, Velocity.diagonal J.start b*sq A (velocity m k w δ ξ M (unit b)) := by
  refine Eq.trans ?_ (quadratic hs A (fun b => velocity m k w δ ξ M (unit b)))
  exact Finset.sum_congr rfl fun i _ => congrArg (fun z => J.p i*sq A z)
    (velocity_expand hd hT hg hξ hδ k w M (J.z i))

#print axioms quadratic
#print axioms velocity_sum

end Keel
end
end Landau.Sharp
