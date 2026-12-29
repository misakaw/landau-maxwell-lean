module
public import Sharp.Roll29Hot
public import Sharp.Roll29Cold
public import Sharp.Branch29Run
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

abbrev Pair (d : ℕ) := Fin d × Fin d
abbrev Sign (d : ℕ) := Cube (Fin d)
abbrev Draw (d : ℕ) := Pair d × Sign d

def coldAngle (d : ℕ) (h : ℝ) := Real.sqrt ((d:ℝ)^2/order d*h)
def hotAngle (h : ℝ) := Real.sqrt (2*h)
def stepSignal (k : Fin d) (x : Space d) (h : ℝ) (w : Sign d) :=
  hotAngle h * sample k x w

theorem cold_sq (hd : 2 ≤ d) (hh : 0 ≤ h) : coldAngle d h ^2 = (d:ℝ)^2/order d*h := by
  have ho := order_pos hd
  exact Real.sq_sqrt (by positivity)

theorem hot_sq (hh : 0 ≤ h) : hotAngle h ^2 = 2*h :=
  Real.sq_sqrt (by positivity)

theorem cold_second (hd : 2 ≤ d) (hh : 0 ≤ h) (k : Fin d) (U : Readout d)
    (f : Space d → ℝ) :
    coldAngle d h ^2/2 *
      (𝔼 p : Pair d, U.eval (gen (cold k p.1 p.2) 0 (gen (cold k p.1 p.2) 0 f))) =
        h*(1/order d/2)*away k U f := by
  rw [cold_sq hd hh,Branch.expect_product]
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fin,← Finset.sum_div]
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have ho := order_pos hd
  change (d : ℝ)^2/order d*h/2*(away k U f / d / d) = _
  field_simp

theorem signal_mean (k : Fin d) (x : Space d) (h : ℝ) :
    (𝔼 w, stepSignal k x h w) = 0 := by
  unfold stepSignal
  rw [← Finset.mul_expect,sample_centered,mul_zero]

theorem impulse (hd : 2 ≤ d) (k : Fin d) (x : Space d) (hh : 0 ≤ h)
    (U V : Readout d) (hf : Poly n f) :
    (𝔼 w : Sign d, (stepSignal k x h w*V.eval f +
      stepSignal k x h w * hotAngle h * U.eval (gen (hot k w) 0 f))) =
      h*(4/order d*U.eval (Hot.twist k (Hot.arm k x) f)) := by
  have he (w : Sign d) : stepSignal k x h w*hotAngle h * U.eval (gen (hot k w) 0 f) =
      h*(2*(sample k x w*U.eval (gen (hot k w) 0 f))) := by
    unfold stepSignal
    rw [show hotAngle h * sample k x w * hotAngle h = hotAngle h^2 * sample k x w by ring,
      hot_sq hh]
    ring
  simp only [he,Finset.expect_add_distrib,← Finset.expect_mul,← Finset.mul_expect,
    hot_signal hd k x U hf]
  rw [signal_mean,zero_mul,zero_add]

theorem signal_var (hd : 2 ≤ d) (k : Fin d) (x : Space d) (hh : 0 ≤ h) :
    (𝔼 w, stepSignal k x h w^2) = 2*h*Hot.transverse k x := by
  simp only [stepSignal,mul_pow,← Finset.mul_expect,hot_sq hh,hot_variance hd]

#print axioms cold_second
#print axioms impulse
#print axioms signal_var

end Roll
end
end Landau.Sharp
