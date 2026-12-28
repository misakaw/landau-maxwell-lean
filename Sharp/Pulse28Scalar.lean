module
public import Sharp.AngleLaw28FourierLaw
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Pulse

open Landau.Dynamics Landau.Velocity.Atom AngleLaw28

variable {p z x y u δ τ R : ℝ} {k X : Space 2}

def wave (x : ℝ) := Complex.exp (Complex.I*x)
def decay := dslope Real.exp 0
def spin := dslope wave 0

@[simp] theorem wave_zero : wave 0 = 1 := by simp [wave]

theorem wave_norm (x : ℝ) : ‖wave x‖ = 1 := by simp [wave,Complex.norm_exp]

theorem wave_cont : Continuous wave := by unfold wave; fun_prop

theorem wave_deriv : HasDerivAt wave Complex.I 0 := by
  have h : HasDerivAt (fun r : ℝ => (r:ℂ)) 1 (0:ℝ) := by
    simpa using! (Complex.ofRealCLM.hasDerivAt (x:=(0:ℝ)))
  simpa [wave] using! (h.const_mul Complex.I).cexp

theorem cont_decay : Continuous decay := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x = 0
  · subst x
    exact continuousAt_dslope_same.mpr Real.differentiableAt_exp
  exact (continuousAt_dslope_of_ne hx).mpr Real.continuous_exp.continuousAt

theorem cont_spin : Continuous spin := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x = 0
  · subst x
    exact continuousAt_dslope_same.mpr wave_deriv.differentiableAt
  exact (continuousAt_dslope_of_ne hx).mpr wave_cont.continuousAt

@[simp] theorem decay_zero : decay 0 = 1 := by simp [decay]
@[simp] theorem spin_zero : spin 0 = Complex.I := by rw [spin,dslope_same,wave_deriv.deriv]

theorem mul_decay (x : ℝ) : x * decay x = Real.exp x - 1 := by
  simpa only [sub_zero,smul_eq_mul,Real.exp_zero,decay] using sub_smul_dslope Real.exp 0 x

theorem mul_spin (x : ℝ) : (x:ℂ) * spin x = wave x - 1 := by
  simpa only [sub_zero,Complex.real_smul,wave_zero,spin] using sub_smul_dslope wave 0 x

theorem decay_range (hx : x ≤ 0) : decay x ∈ Icc (0:ℝ) 1 := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp
  constructor
  · by_contra! hneg
    have hm := mul_pos_of_neg_of_neg h hneg
    rw [mul_decay] at hm
    linarith [Real.exp_le_one_iff.mpr h.le]
  by_contra! hbig
  have hm := mul_neg_of_neg_of_pos h (sub_pos.mpr hbig)
  rw [mul_sub,mul_one,mul_decay] at hm
  linarith [Real.add_one_le_exp x]

theorem spin_bound (x : ℝ) : ‖spin x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hx)).mp
  rw [mul_one,← Complex.norm_real x,← norm_mul,mul_spin]
  simpa only [Complex.norm_real,wave] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=x))

theorem cos_diff (x : ℝ) :
    Real.cos x - 1 = -(x^2/2)*Real.sinc (x/2)^2 := by
  rw [show Real.cos x = 1-2*Real.sin (x/2)^2 by
    simpa only [show 2*(x/2) = x by ring]
      using Real.cos_two_mul_eq_one_sub (x/2)]
  by_cases hx : x = 0
  · simp [hx]
  rw [Real.sinc_of_ne_zero (by positivity : x/2 ≠ 0)]
  field_simp
  ring

#print axioms mul_spin
#print axioms decay_range
#print axioms cos_diff

end Pulse

end
end Landau.Sharp
