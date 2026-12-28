module
public import Sharp.Charge28Bill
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

namespace Prompt
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ : ℝ}

variable {A B : ℝ}

def fee (δ A B T t : ℝ) :=
  let x := Axial.timeX t
  δ/2*(Early.lowWeight A B T*unit x/2 + 2*(A+5*B)*δ*x^2/9)

def feeRate (δ A B T t : ℝ) :=
  let x := Axial.timeX t
  δ/2*(Early.lowWeight A B T*(y x)^2 + 4*(A+5*B)*δ*x*y x/9)

theorem fee_diff (δ A B T t : ℝ) : HasDerivAt (fee δ A B T) (feeRate δ A B T t) t := by
  have hx := first t
  have hy : HasDerivAt (fun s => y (Axial.timeX s)) (-y (Axial.timeX t)) t :=
    hx.const_sub 1
  have hu := ((hy.pow 2).const_sub 1).const_mul (Early.lowWeight A B T)
  have hp := ((hx.pow 2).const_mul (2*(A+5*B)*δ)).div_const 9
  apply (((hu.div_const 2).add hp).const_mul (δ/2)).congr_deriv
  simp only [feeRate]
  ring_nf

theorem fee_zero (δ A B T : ℝ) : fee δ A B T 0 = 0 := by
  norm_num [fee,unit,y,Axial.timeX]

theorem unit_power (t : ℝ) (n : ℕ) :
    y (Axial.timeX t)^n = Real.exp (-(n:ℝ)*t) := by
  rw [y,Axial.timeX,sub_sub_cancel,← Real.exp_natCast_mul]
  congr 1
  ring_nf

theorem fee_end (δ A B T : ℝ) :
    fee δ A B T T =
      A*allowanceH (Axial.timeX T) δ+B*allowanceC (Axial.timeX T) δ := by
  have h₂ := unit_power T 2
  have h₅ := unit_power T 5
  norm_num at h₂ h₅
  simp only [fee,allowanceH,allowanceC,bh,bc,Early.lowWeight,h₂,h₅]
  ring_nf

theorem time_product (t : ℝ) : t*y (Axial.timeX t) ≤ Axial.timeX t := by
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) (Real.exp_pos (-t)).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hh
  rw [y,Axial.timeX,sub_sub_cancel]
  linarith only [hh]

theorem extra_rate (hn : Standard μ₀) (ha : 0 < A) (hb : 0 < B)
    (hk : ∀ i, Velocity.diagonal μ₀ i ≤ Velocity.diagonal μ₀ k) (ht : 0 < t) (T : ℝ) :
    Turn.adjustment μ₀ k (axis k A B) T t ≤ feeRate (diffusivity μ₀ k) A B T t := by
  have hp := Early.axis_pos k ha hb
  have hc := Turn.exposure Early.h3 hn hk hp (fun _ hi => Early.weight_eq hi A B T)
    (fun i hi => show axis k A B i = B by simp [axis,hi]) ht.le
  rw [Early.axis_mean,Early.q3,show ((3:ℕ):ℝ) = 3 by norm_num] at hc
  apply hc.trans
  have hy : 0 < y (Axial.timeX t) := by
    rw [y,Axial.timeX,sub_sub_cancel]
    exact Real.exp_pos _
  have hδ := hn.diffusivity_nonneg Early.h3 k
  have hu := mul_le_mul_of_nonneg_left (time_product t)
    (show 0 ≤ 2*(A+5*B)*(diffusivity μ₀ k)^2*y (Axial.timeX t)/9 by positivity)
  unfold feeRate
  simp only [show Axial.r = y from rfl]
  linarith only [hu]

#print axioms fee_end
#print axioms extra_rate

end Prompt

end Dual

end
end Landau.Sharp
