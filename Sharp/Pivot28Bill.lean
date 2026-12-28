module
public import Sharp.Digits28PivotBound
public import Sharp.Pivot28Gauge
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Prompt.Pivot
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ κ : ℝ}

open Digits.Term

def baseH (x δ : ℝ) := Digits.D3.Pivot.costH x δ
def baseC (x δ : ℝ) := Digits.D3.Pivot.costC x δ
def rateH (x δ : ℝ) := y x*Digits.D3.Pivot.slopeH x δ
def rateC (x δ : ℝ) := y x*Digits.D3.Pivot.slopeC x δ

def PH (x δ : ℝ) := baseH x δ+allowanceH x δ
def PC (x δ : ℝ) := baseC x δ+allowanceC x δ
theorem eval_fh (x δ : ℝ) : (Digits.D3.Pivot.fh X Y).eval x δ = taxH x δ := by
  norm_num [Digits.D3.Pivot.fh,Digits.D3.Pivot.heat,Digits.D3.Pivot.z,Digits.D3.Pivot.r,Digits.D3.Pivot.ratio,
    taxH,heat,Prompt.heat,bump,z,R,y,eval]

theorem eval_fc (x δ : ℝ) : (Digits.D3.Pivot.fc X Y).eval x δ = taxCNum x δ := by
  norm_num [Digits.D3.Pivot.fc,Digits.D3.Pivot.heat,Digits.D3.Pivot.z,Digits.D3.Pivot.r,Digits.D3.Pivot.ratio,
    Digits.D3.Pivot.dnom,taxCNum,linear,source,invNum,den,heat,Prompt.heat,bump,z,R,y,eval]

theorem eval_den (x δ : ℝ) : (Digits.D3.Pivot.dnom X).eval x δ = den x := by
  norm_num [Digits.D3.Pivot.dnom,Digits.D3.Pivot.r,Digits.D3.Pivot.ratio,den,R,y,eval]

theorem rates (hx : 0 ≤ x) (ht : x ≤ 1/39) (hd : 0 ≤ δ) (he : δ ≤ 1/200) :
    -4*baseH x δ+baseC x δ+taxH x δ ≤ rateH x δ ∧
    2*baseH x δ-3*baseC x δ+taxC x δ ≤ rateC x δ := by
  obtain ⟨hh,hc⟩ := Digits.D3.Pivot.bounds hx ht hd he
  have hy : (Digits.D3.Pivot.ratio X).eval x δ = y x := by norm_num [Digits.D3.Pivot.ratio,y,eval]
  simp only [Digits.D3.Pivot.hot,Digits.D3.Pivot.cold,eval_mul,eval_add,eval_sub,
    hy,eval_fh,eval_fc,eval_den] at hh hc
  rw [show eval x δ 4 = 4 by norm_num [eval] ] at hh
  rw [show eval x δ 2 = 2 by norm_num [eval],show eval x δ 3 = 3 by norm_num [eval] ] at hc
  change 0 ≤ rateH x δ+4*baseH x δ-baseC x δ-taxH x δ at hh
  change 0 ≤ (rateC x δ-2*baseH x δ+3*baseC x δ)*den x-taxCNum x δ at hc
  refine ⟨by linarith only [hh],?_⟩
  rw [taxC,add_comm,← le_sub_iff_add_le,div_le_iff₀ (den_pos x)]
  linarith only [hc]

theorem first (s : ℝ) : HasDerivAt Axial.timeX (y (Axial.timeX s)) s :=
  Axial.timeX_deriv s
theorem baseH_deriv (δ s : ℝ) :
    HasDerivAt (fun t => baseH (Axial.timeX t) δ) (rateH (Axial.timeX s) δ) s := by
  rw [rateH,mul_comm]
  exact (Digits.D3.Pivot.costH_derivative (Axial.timeX s) δ).comp s (first s)
theorem baseC_deriv (δ s : ℝ) :
    HasDerivAt (fun t => baseC (Axial.timeX t) δ) (rateC (Axial.timeX s) δ) s := by
  rw [rateC,mul_comm]
  exact (Digits.D3.Pivot.costC_derivative (Axial.timeX s) δ).comp s (first s)

#print axioms rates
#print axioms baseH_deriv

end Prompt.Pivot

end Dual

end
end Landau.Sharp
