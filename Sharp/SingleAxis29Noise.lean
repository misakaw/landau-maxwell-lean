module
public import Sharp.SingleAxis29Clean
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace SingleAxis
variable {d : ℕ}

open Landau.Velocity.Atom Landau.Velocity.Walk
open Recursion (Linear Index State LinMat swing bend basis)
open Matrix (vecMulVec)
open Flex (Mat)
open Hinge (Coefs diag carry pushed)
open scoped Matrix BigOperators
variable {q : ℕ} {k i j : Fin (q+1)} {A B : Mat (q+1)} {x u : Space (q+1)}
  {F G : Space (q+1) → ℝ} {w v : Coefs} {a θ : ℝ}
open Dual.SplitHeat.BeamModel (beta)
open Intrinsic (entries variation)
open Recursion (P Pdot Q Qdot source first second mean cov velocity rate pack)
variable {l ξ r b c : ℝ} {Z : State (q+1)}

theorem Clean.noise (h : Clean q w v) (k : Fin (q+1)) (a : ℝ)
    (Z : State (q+1)) (u : Fin q) :
    let e := axis k u
    let M := swing k e (w .hot) (w .width)
    let N := swing k e (v .hot) (v .width)
    SingleAxis.noise k a w v Z u =
      pack 0 0 (M *ᵥ mean Z + Z .one • ((-a) • e))
        (N *ᵥ mean Z + M *ᵥ velocity Z)
        (Recursion.pair M (cov Z)) (Recursion.pair N (cov Z)+Recursion.pair M (rate Z)) := by
  obtain ⟨he,hf⟩ := h.front k (axis k u)
  simp only [SingleAxis.noise,first,dotProduct_zero,zero_mul,he,hf,Recursion.kick,
    h.cold,h.dCold,one_mul,neg_zero,zero_smul,smul_zero,add_zero]

#print axioms Clean.noise

end SingleAxis
end
end Landau.Sharp
