module
public import Sharp.Recursion29Coeffs
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Recursion
variable {d : ℕ}

open Loom (Row Table Slots atWord applyTo)
open scoped BigOperators
variable {ι α β : Type*} {f g : Row ι → ℝ}
open Matrix (vecMulVec)
open Flex (Mat)
open Hinge (Coefs diag block motion tangent deposit carry pushed)
open scoped Matrix
variable {O A B : Mat d} {k i j : Fin d} {x u : Space d}
    {F : Space d → ℝ} {w v : Coefs} {a θ : ℝ}
open Roll (Sign Pair)
open Hinge (Fixed)
variable {z : Space d} {X : State d} {h : ℝ} {D : Data d}
variable {Y : Type*} [TopologicalSpace Y]

@[fun_prop] theorem pack_cont {r b : Y → ℝ} {x y : Y → Space d} {C D : Y → Mat d}
    (hr : Continuous r) (hb : Continuous b) (hx : Continuous x) (hy : Continuous y)
    (hc : Continuous C) (hd : Continuous D) :
    Continuous (fun s => pack (r s) (b s) (x s) (y s) (C s) (D s)) := by
  apply continuous_pi
  intro i
  cases i with
  | one => exact hr
  | signal => exact hb
  | pos i => exact (continuous_apply i).comp hx
  | vel i => exact (continuous_apply i).comp hy
  | cov i j => exact hc.matrix_elem i j
  | rate i j => exact hd.matrix_elem i j

@[fun_prop] theorem swing_cont (k : Fin d) {u : Y → Space d} {a b : Y → ℝ}
    (hu : Continuous u) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun s => swing k (u s) (a s) (b s)) := by
  unfold swing
  exact (ha.smul (continuous_const.matrix_vecMulVec hu)).sub
    (hb.smul (hu.matrix_vecMulVec continuous_const))

@[fun_prop] theorem bend_cont (k : Fin d) {u : Y → Space d} {a b c : Y → ℝ}
    (hu : Continuous u) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun s => bend k (u s) (a s) (b s) (c s)) := by
  simp only [bend,Hinge.diag_combo]
  exact ((hb.smul continuous_const).add ((ha.sub hb).smul continuous_const)).add
    (hc.smul (hu.matrix_vecMulVec hu))

theorem first_cont (k : Fin d) (a : ℝ) (X : State d) :
    Continuous (fun z : Data d × Space d =>
      first k a z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2 X) := by
  unfold first pair P Pdot kick
  apply pack_cont <;> fun_prop

theorem second_cont (k : Fin d) (a : ℝ) (X : State d) :
    Continuous (fun z : Data d × Space d =>
      second k a z.1.2.1 z.1.2.2.1 z.1.1 z.2 X) := by
  simp only [second,delta,deltaDot,pair,P,Pdot,Q,Qdot,bias,carry,pushed,source,Hinge.diag_combo]
  apply pack_cont <;> fun_prop

theorem leading_cont (k : Fin d) (a : ℝ) :
    Continuous (fun z : Data d × Space d => leading k a z.1 z.2) :=
  continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply i).comp (first_cont k a (basis j))

theorem trailing_cont (k : Fin d) (a : ℝ) :
    Continuous (fun z : Data d × Space d => trailing k a z.1 z.2) :=
  continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply i).comp (second_cont k a (basis j))

#print axioms leading_cont
#print axioms trailing_cont

end Recursion
end
end Landau.Sharp
