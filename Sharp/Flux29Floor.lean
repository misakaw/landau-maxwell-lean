module
public import Sharp.Flux29Clock
public import Sharp.Trace29InverseEntry
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Flux
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Readout Grid)
open Stage Roll
open Chord (driftWidth)
variable {μ : Measure (Space d)} {T r t h s m : ℝ}
  {x z : Space d} {k : Fin d} {i n : ℕ} {f : Space d → ℝ}
open Flex (Mat)
open scoped Matrix MatrixOrder
variable {A Q : Mat d} {X : State d} {g : Grid T}

theorem spin_floor (X : State d) (hX : r • (1 : Mat d) ≤ X.Q)
    (ha : Simple A) (t : ℝ) : r • (1 : Mat d) ≤ (X.spin A t).Q := by
  apply Matrix.le_iff.mpr
  have hp : (X.Q-r • (1 : Mat d)).PosSemidef := Matrix.le_iff.mp hX
  have hh := hp.conjTranspose_mul_mul_same (turn A t)ᵀ
  have he : ((turn A t)ᵀ)ᴴ = turn A t := by simp
  rw [he,mul_sub,sub_mul,mul_smul_comm,mul_one,smul_mul_assoc,ha.orthogonal'] at hh
  exact hh

theorem heat_floor (hd : 2 ≤ d) (hμ : Standard μ) (s : ℝ) (hh : 0 < h) :
    (scale h - thermalFactor d s*driftWidth d h) • (1 : Mat d) ≤
      h • Matrix.diagonal (fun b => 2*diagonal μ s h b) := by
  let v := fun b => h*(2*diagonal μ s h b)
  have hu := Trace29.rotatedDiag_ge_const (1 : Mat d) v _
    (by simp) (part_floor hd hμ s hh)
  have he : h • Matrix.diagonal (fun b => 2*diagonal μ s h b) = Matrix.diagonal v := by
    ext i j
    simp [Matrix.diagonal_apply,v]
  rw [he]
  simpa only [Trace29.rotatedDiag,Matrix.transpose_one,one_mul,mul_one] using hu

theorem inject_floor (hd : 2 ≤ d) (hμ : Standard μ) (hh : 0 < h)
    (hX : fisherClock d s • (1 : Mat d) ≤ X.Q) :
    fisherClock d (s+h) • (1 : Mat d) ≤
      ((X.drift h).inject (diagonal μ s h) h).Q := by
  have hp := smul_le_smul_of_nonneg_left hX (Real.exp_pos (-2*h)).le
  rw [clock_add,add_smul,← smul_smul]
  exact add_le_add hp (heat_floor hd hμ s hh)

theorem step_floor (hd : 2 ≤ d) (hμ : Standard μ) (hh : 0 < h)
    (hX : fisherClock d s • (1 : Mat d) ≤ X.Q) (k : Fin d) (u : Draw d) :
    fisherClock d (s+h) • (1 : Mat d) ≤ (X.step k h (diagonal μ s h) u).Q :=
  inject_floor (X:=X.second k h u) hd hμ hh
    (spin_floor _ (spin_floor X hX (cold_simple k u.1.1 u.1.2) _) (hot_simple hd k u.2) _)

#print axioms step_floor

end Flux
end
end Landau.Sharp
