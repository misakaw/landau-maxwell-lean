module
public import Sharp.SingleAxis29Step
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

structure Clean (q : ℕ) (w v : Coefs) : Prop where
  cold : w .cold = 1
  dCold : v .cold = 0
  bias : w .bias = 0
  dBias : v .bias = 0
  center : w .expand + (q:ℝ)⁻¹*w .project = 0
  dCenter : v .expand + (q:ℝ)⁻¹*v .project = 0

theorem clean (hd : 4 ≤ q+1) (hl : l ∈ Icc (0:ℝ) 1) (hξ : ξ ∈ Ioo (0:ℝ) 1)
    (hr : r ∈ Icc (0:ℝ) 1) :
    Clean q (entries (q+1) l ξ r 0) (variation (q+1) l ξ r 0) := by
  have hm : ξ ∈ Ico (0:ℝ) 1 := Ioo_subset_Ico_self hξ
  have hdv := Intrinsic.entries_deriv hd hl (Intrinsic.zero_valid hm hr) hξ.1
  have hb : beta (q+1) = (q:ℝ)⁻¹ := by simp [beta,order]
  have hk (y : ℝ) : entries (q+1) l y r 0 .expand +
      (q:ℝ)⁻¹ * entries (q+1) l y r 0 .project = 0 := by
    rw [← hb]
    exact Intrinsic.center_at (q+1) y r
  refine ⟨Intrinsic.outCold_at hd hm hr,?_,Intrinsic.bias_at _ _ _,?_,hk _,?_⟩
  · apply (hdv .cold).unique
    refine (hasDerivAt_const ξ (1:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hξ.1 hξ.2] with y hy
    exact Intrinsic.outCold_at hd (Ioo_subset_Ico_self hy) hr
  · apply (hdv .bias).unique
    exact (hasDerivAt_const ξ (0:ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => Intrinsic.bias_at (q+1) y r)
  · apply ((hdv .expand).add ((hdv .project).const_mul (q:ℝ)⁻¹)).unique
    exact (hasDerivAt_const ξ (0:ℝ)).congr_of_eventuallyEq (Eventually.of_forall hk)

theorem Clean.front (h : Clean q w v) (k : Fin (q+1)) (u : Space (q+1)) :
    P k w u = swing k u (w .hot) (w .width) ∧
    Pdot k w v u = swing k u (v .hot) (v .width) := by
  simp [P,Pdot,h.cold,h.dCold]

theorem Clean.back (h : Clean q w v) (k : Fin (q+1)) (u : Space (q+1)) :
    Q k w u = Recursion.bend k u 0 (w .expand) (w .project) ∧
    Qdot k w v u = Recursion.bend k u 0 (v .expand) (v .project) := by
  simp [Q,Qdot,h.bias,h.dBias]

#print axioms clean

end SingleAxis
end
end Landau.Sharp
