import Landau.Paper
import NewBounds.AllMass
import NewBounds.EscapeResult
import NewBounds.SharpGap

open Filter Landau Landau.Velocity
open scoped Topology ENNReal

/- 独立核实文件。只依赖原工程和 NewBounds，未改动简报中的声明。 -/
namespace LandauReview
set_option autoImplicit false

/-- 把 Growth.rate 的上下界写成简报中使用的极限。 -/
theorem denominator_limit :
    Tendsto (fun d : ℕ => Improved.bound d / (d:ℝ)) atTop (𝓝 2) := by
  have hq : Tendsto High.qDim atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (a + 1))] with d hd
    exact le_sub_iff_add_le.mpr hd
  have hs := Real.tendsto_sqrt_atTop.comp hq
  have hu : Tendsto (fun d : ℕ =>
      2 + (25/8)/Real.sqrt (High.qDim d) + 5/High.qDim d) atTop (𝓝 2) := by
    simpa only [add_zero, Function.comp_def] using
      ((tendsto_const_nhds (x := (2:ℝ))).add
        ((tendsto_const_nhds (x := (25/8:ℝ))).div_atTop hs)).add
        ((tendsto_const_nhds (x := (5:ℝ))).div_atTop hq)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_ge_atTop 5] with d hd
    rw [Improved.bound, ite_eq_right (by omega : d ≠ 2)]
    exact (High.Better.rate hd).1
  · filter_upwards [eventually_ge_atTop 5] with d hd
    rw [Improved.bound, ite_eq_right (by omega : d ≠ 2)]
    exact (High.Better.rate hd).2
#print axioms denominator_limit

/-- 针对指定时刻，明确给出初始代价有限的非径向见证。 -/
theorem finite_witness {d : ℕ} {t : ℝ} (hd : 2 ≤ d) (ht : 0 < t) :
    ∃ f : ℝ → Space d → ℝ, JQHL.SmoothInitial f ∧
      closedD (f 0) < ⊤ ∧
      ¬ (∀ v w, r2 v = r2 w → f 0 v = f 0 w) ∧
      ENNReal.ofReal (d / (Real.exp (2*t)-1)) < closedD (f t) := by
  obtain ⟨n,f,hf,hB,hn,hr,hs,_⟩ := Escape.finite_separation hd ht
  have h := hr.trans hs
  rw [Round.optimal hd ht, Landau.Dynamics.extendedDecayProfile_top ht,
    Landau.Dynamics.decayCap] at h
  exact ⟨f,hf,hB.trans_lt (by simp),hn,h⟩

#print axioms finite_witness

/-- 原分母来自本项目的上一版比较定理。 -/
noncomputable def oldDenominator (d : ℕ) : ℝ := 128*(d:ℝ)

-- 依据 NewBounds/evidence/Inspect.lean.in 的检查，在整个命题中恢复旧分母。
open Lean in
run_cmd do
  let env := (← getEnv).toKernelEnv
  let some old := env.find? ``Landau.Paper.comparison | throwError "missing comparison"
  let some improved := env.find? ``Landau.Paper.improved_comparison | throwError "missing improved comparison"
  let some value := env.find? ``oldDenominator | throwError "missing reference denominator"
  let some (.lam _ _ body _) := value.value? true | throwError "missing reference lambda"
  let restored := improved.type.replace fun e =>
    if e.isAppOfArity ``Improved.bound 1 then some (body.instantiate1 e.appArg!) else none
  if restored == improved.type then throwError "denominator did not change"
  let expanded := restored.replace fun e => do
    guard (e.isConstOf `LandauReview.oldDenominator._proof_1)
    let ci ← env.find? `LandauReview.oldDenominator._proof_1
    guard ci.isTheorem
    ci.value? true
  unless expanded == old.type do throwError "unexpected difference in theorem types"
  logInfo "Restored comparison matches the entire original type."
end LandauReview
