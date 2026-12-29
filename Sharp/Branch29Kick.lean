module
public import Sharp.Roll29Average
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Branch
variable {d : ℕ}

open scoped BigOperators
open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open March (Readout Grid)
open Roll
variable {T r c h : ℝ} {x z : Space d} {k : Fin d} {i n : ℕ}
  {M : ℝ → Space d} {f : Space d → ℝ}

theorem signal_third (k : Fin d) (x : Space d) (h : ℝ) :
    (𝔼 w, stepSignal k x h w^3) = 0 := by
  simp only [stepSignal,mul_pow,sample_draw,← Finset.mul_expect,Coins.third,mul_zero]

theorem signal_fourth (hd : 2 ≤ d) (k : Fin d) (x : Space d) (hh : 0 ≤ h) :
    (𝔼 w, stepSignal k x h w^4) ≤ 3*(2*h*Hot.transverse k x)^2 := by
  rw [← signal_var hd k x hh]
  simp only [stepSignal,mul_pow,sample_draw,← Finset.mul_expect,Coins.fourth,Coins.second]
  refine (mul_le_mul_of_nonneg_left
    (sub_le_self _ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (Finset.sum_nonneg (fun i _ => by positivity)))) (by positivity)).trans_eq ?_
  ring

theorem signal_add_sq (hd : 2 ≤ d) (k : Fin d) (x : Space d) (hh : 0 ≤ h) (y : ℝ) :
    (𝔼 u : Draw d, (y+stepSignal k x h u.2)^2) = y^2 + 2*h*Hot.transverse k x := by
  let _ : Nonempty (Fin d) := ⟨k⟩
  rw [Branch.expect_product]
  simp only [add_sq,Finset.expect_add_distrib,Fintype.expect_const,
    ← Finset.mul_expect,signal_mean,signal_var hd k x hh,mul_zero,add_zero]

theorem signal_add_fourth (hd : 2 ≤ d) (k : Fin d) (x : Space d) (hh : 0 ≤ h) (y : ℝ) :
    (𝔼 u : Draw d, (y+stepSignal k x h u.2)^4) ≤
      y^4 + (6*(2*h*Hot.transverse k x))*y^2 + 3*(2*h*Hot.transverse k x)^2 := by
  let _ : Nonempty (Fin d) := ⟨k⟩
  rw [Branch.expect_product]
  have hex (z : ℝ) : (y+z)^4 = y^4+(4*y^3)*z+(6*y^2)*z^2+(4*y)*z^3+z^4 := by ring
  simp only [hex,Finset.expect_add_distrib,Fintype.expect_const,← Finset.mul_expect,
    signal_mean,signal_var hd k x hh,signal_third,mul_zero,add_zero]
  linarith only [signal_fourth hd k x hh]

#print axioms signal_add_sq
#print axioms signal_add_fourth

end Branch
end
end Landau.Sharp
