module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.Linarith
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Intrinsic

variable {x : ℝ}

/-- Divided exponentials and logarithms with the removable values
filled in by differentiation. -/
def exprel := dslope Real.exp 0
def exprel₂ := dslope exprel 0
def logrel (x : ℝ) := dslope Real.log 1 (1-x)

theorem exp_sub (x : ℝ) : x * exprel x = Real.exp x-1 := by
  simpa only [exprel,sub_zero,smul_eq_mul,Real.exp_zero] using sub_smul_dslope Real.exp 0 x

@[simp] theorem exprel_zero : exprel 0 = 1 := by
  rw [exprel,dslope_same,(Real.hasDerivAt_exp 0).deriv,Real.exp_zero]

theorem rel_sub (x : ℝ) : x * exprel₂ x = exprel x-1 := by
  simpa only [exprel₂,sub_zero,smul_eq_mul,exprel_zero] using sub_smul_dslope exprel 0 x

theorem log_sub (x : ℝ) : x * logrel x = -Real.log (1-x) := by
  have hh := sub_smul_dslope Real.log 1 (1-x)
  rw [show 1-x-1 = -x by ring,smul_eq_mul,neg_mul,Real.log_one,sub_zero] at hh
  unfold logrel
  linarith only [hh]

@[simp] theorem logrel_zero : logrel 0 = 1 := by
  rw [logrel,sub_zero,dslope_same,(Real.hasDerivAt_log one_ne_zero).deriv,inv_one]

theorem logrel_pos (hx : 0 ≤ x) (hh : x < 1) : 0 < logrel x := by
  rcases hx.eq_or_lt with rfl|hp
  · simp
  exact pos_of_mul_pos_right ((log_sub x).symm ▸
    neg_pos.mpr (Real.log_neg (sub_pos.mpr hh) (sub_lt_self _ hp)) : 0 < x*logrel x) hp.le

theorem exprel_analytic (x : ℝ) : AnalyticAt ℝ exprel x :=
  analyticAt_dslope.mpr analyticAt_rexp

theorem exprel₂_analytic (x : ℝ) : AnalyticAt ℝ exprel₂ x :=
  analyticAt_dslope.mpr (exprel_analytic _)

theorem logrel_analytic (hx : x < 1) : AnalyticAt ℝ logrel x :=
  (show AnalyticAt ℝ (dslope Real.log 1) (1-x) from
    analyticAt_dslope.mpr (analyticAt_log (sub_pos.mpr hx))).comp
      (show AnalyticAt ℝ (fun z => 1-z) x by fun_prop)

theorem sinc_analytic (x : ℝ) : AnalyticAt ℝ Real.sinc x := by
  rw [Real.sinc_eq_dslope,analyticAt_dslope]
  exact Real.analyticAt_sin

theorem sin_eq (x : ℝ) : Real.sin x = x*Real.sinc x := by
  rw [Real.sinc_eq_dslope]
  simpa only [sub_zero,smul_eq_mul,Real.sin_zero] using (sub_smul_dslope Real.sin 0 x).symm

theorem cos_eq {h a : ℝ} (hh : a^2 = 2*h) :
    Real.cos a = 1-h*Real.sinc (a/2)^2 := by
  have he := Real.cos_two_mul_eq_one_sub (a/2)
  rw [show 2*(a/2) = a by ring,sin_eq] at he
  rw [he, mul_pow, div_pow, hh]
  ring

#print axioms logrel_analytic
#print axioms cos_eq

end Intrinsic
end
end Landau.Sharp
