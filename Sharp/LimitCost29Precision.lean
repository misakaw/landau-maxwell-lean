module
public import Sharp.Hinge29Bound
public import Sharp.Arch29Factor
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace LimitCost
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open Flex (Mat)
open Arch (units time amount)
open Keel (low high)
open Hinge (precision adjusted corrected split)
open scoped Matrix BigOperators
variable {T ξ δ a b v : ℝ} {k i j : Fin d} {x : Space d}

def scales (k : Fin d) (T δ ξ : ℝ) :=
  units k (amount T δ ξ) (time ξ)

def gap (d : ℕ) (T δ ξ : ℝ) := (low d T δ ξ * high d T δ ξ)⁻¹

def intercept (k : Fin d) (T δ ξ : ℝ) (i j : Fin d) :=
  gap d T δ ξ * (low d T δ ξ + high d T δ ξ) *
    (scales k T δ ξ i * scales k T δ ξ j) * (1 : Mat d) i j

def slope (k : Fin d) (T δ ξ : ℝ) (i j : Fin d) :=
  gap d T δ ξ * (scales k T δ ξ i * scales k T δ ξ j)^2

theorem entry (k : Fin d) (T δ ξ : ℝ) (A : Mat d) (i j : Fin d) :
    precision k T δ ξ A i j =
      intercept k T δ ξ i j - slope k T δ ξ i j*A i j := by
  have he : Hinge.terminalScale k T δ ξ = Matrix.diagonal (scales k T δ ξ) := rfl
  simp only [precision,he,Hinge.carry,Keel.secant,Matrix.diagonal_transpose,
    Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.smul_apply,Matrix.sub_apply,
    smul_eq_mul,intercept,slope,gap]
  ring

theorem adjust (k : Fin d) (a b : ℝ) (x u : Space d) (i : Fin d) :
    adjusted k a b x u i = u i - split k a b i * x i := by
  rw [Hinge.adjusted,Pi.sub_apply,Hinge.diag,Matrix.mulVec_diagonal]

theorem low_cont (hξ : ξ ∈ Ioo (0:ℝ) 1) (d : ℕ) (T δ : ℝ) :
    ContinuousAt (low d T δ) ξ := by
  have ht := (Arch.time_diff hξ).continuousAt
  have ha := (Arch.amount_diff T δ ξ).continuousAt
  unfold low bandClock fisherClock thermalFactor
  fun_prop

theorem high_cont (hd : 4 ≤ d) (hξ : ξ ∈ Ioo (0:ℝ) 1) (T δ : ℝ) :
    ContinuousAt (high d T δ) ξ :=
  (Arch.cap_diff hξ (d:=d) (by omega) T δ).continuousAt

variable (hd : 4 ≤ d) (hT : 0 < T) (hδ : δ ∈ Icc 0 (scale T))
  (hξ : ξ ∈ Ioo (0:ℝ) 1) (hy : ξ ≤ 1/10)
include hd hT hδ hξ hy

theorem gap_cont : ContinuousAt (gap d T δ) ξ := by
  obtain ⟨hl,hu⟩ := Arch.widths hd hT hδ hξ hy
  exact ((low_cont hξ d T δ).mul (high_cont hd hξ T δ)).inv₀
    (mul_pos hl (hl.trans_le hu)).ne'

theorem intercept_cont (k i j : Fin d) :
    ContinuousAt (fun t => intercept k T δ t i j) ξ :=
  (((gap_cont hd hT hδ hξ hy).mul ((low_cont hξ d T δ).add (high_cont hd hξ T δ))).mul
    ((Arch.unit_diff hd hT hδ hξ k i).continuousAt.mul
      (Arch.unit_diff hd hT hδ hξ k j).continuousAt)).mul continuousAt_const

theorem slope_cont (k i j : Fin d) :
    ContinuousAt (fun t => slope k T δ t i j) ξ :=
  (gap_cont hd hT hδ hξ hy).mul (((Arch.unit_diff hd hT hδ hξ k i).continuousAt.mul
    (Arch.unit_diff hd hT hδ hξ k j).continuousAt).pow 2)

#print axioms entry
#print axioms intercept_cont
#print axioms slope_cont

end LimitCost
end
end Landau.Sharp
