module
public import Sharp.Roll29Average
public import Sharp.Roll29Flow
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Roll
variable {d : ℕ}

open Flex (Mat)
open scoped Matrix
variable {A B Q : Mat d} {Y u z : Space d} {i j k : Fin d} {s t : ℝ}
open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Angular
open scoped BigOperators
open Seed
open March (Readout)
variable {n : ℕ} {f : Space d → ℝ} {x : Space d}
open Coins
variable {a b h : ℝ}


/-- Keep the post-cold readout only on the term that is odd in
the new signs. Independence removes it exactly. -/
def leading (k : Fin d) (h : ℝ) (M : Space d) (U : Readout d)
    (V : Pair d → Readout d) (f : Space d → ℝ) (u : Draw d) :=
  let a := coldAngle d h
  let b := hotAngle h
  let A := cold k u.1.1 u.1.2
  let B := hot k u.2
  U.eval f + a*U.eval (gen A 0 f) +
    a^2/2*U.eval (gen A 0 (gen A 0 f)) +
    b*(V u.1).eval (gen B 0 f) + b^2/2*U.eval (gen B 0 (gen B 0 f)) +
    h*(U.eval (gen (-1) 0 f) + U.eval (gen 0 M f))

theorem leading_avg (hd : 2 ≤ d) (k : Fin d) (hh : 0 ≤ h) (M : Space d) (U : Readout d)
    (V : Pair d → Readout d) (hf : Poly n f) :
    (𝔼 u, leading k h M U V f u) = U.eval f + h*U.eval (Velocity.backward M f) := by
  let _ : Nonempty (Fin d) := ⟨k⟩
  rw [Branch.expect_product]
  simp only [leading,Finset.expect_add_distrib,← Finset.mul_expect,Fintype.expect_const,
    hot_first k _ hf,hot_second hd k U hf,cold_centered k U hf]
  rw [cold_second hd hh,hot_sq hh,backward_eval M U hf,Roll.split k U hf]
  ring

def signedLeading (k : Fin d) (x : Space d) (h : ℝ) (U : Readout d)
    (V : Pair d → Readout d) (f : Space d → ℝ) (u : Draw d) :=
  stepSignal k x h u.2*(V u.1).eval f +
    stepSignal k x h u.2*hotAngle h*U.eval (gen (hot k u.2) 0 f)

theorem signed_avg (hd : 2 ≤ d) (k : Fin d) (x : Space d) (hh : 0 ≤ h)
    (U : Readout d) (V : Pair d → Readout d) (hf : Poly n f) :
    (𝔼 u, signedLeading k x h U V f u) =
      h*(4/order d*U.eval (Hot.twist k (Hot.arm k x) f)) := by
  let _ : Nonempty (Fin d) := ⟨k⟩
  rw [Branch.expect_product]
  simp only [signedLeading,impulse hd k x hh U _ hf,Fintype.expect_const]

#print axioms leading_avg
#print axioms signed_avg

end Roll
end
end Landau.Sharp
