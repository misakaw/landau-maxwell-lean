module
public import Sharp.EndpointDensity
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace AxialMix
variable {d : ℕ}

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular Landau.Velocity.Walk
open ProbabilityTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V W : Ω → ℝ} {c v a b x y : ℝ}

def embed (x : ℝ) : Space 1 := fun _ => x

def normal (v x : ℝ) := gauss v (embed x)

def density (P : Measure Ω) (V : Ω → ℝ) (x : ℝ) := ∫ w, normal (V w) x ∂P

def numerator (P : Measure Ω) (V : Ω → ℝ) (x : ℝ) :=
  ∫ w, normal (V w) x*(-x/V w) ∂P

def score (P : Measure Ω) (V : Ω → ℝ) (x : ℝ) :=
  numerator P V x / density P V x

structure Valid (c : ℝ) (V : Ω → ℝ) : Prop where
  pos : 0 < c
  lower : ∀ w, c ≤ V w
  meas : Measurable V

theorem normal_eq (v x : ℝ) :
    normal v x = (Real.sqrt (Real.pi*(2*v)))⁻¹ * Real.exp (-(x^2)/(2*v)) := by
  simp [normal,gauss,r2,embed]

theorem normal_pdf (v : ℝ≥0) (x : ℝ) : normal v x = gaussianPDFReal 0 v x := by
  simp only [normal_eq,gaussianPDFReal_def,sub_zero,show Real.pi*(2*(v:ℝ)) = 2*Real.pi*v by ring]

theorem normal_pos (hv : 0 < v) (x : ℝ) : 0 < normal v x := gauss_pos _ hv

def bound (c : ℝ) := (Real.sqrt (Real.pi*(2*c)))⁻¹

theorem normal_bound (hc : 0 < c) (hv : c ≤ v) (x : ℝ) :
    ‖normal v x‖ ≤ bound c := by
  have h := hc.trans_le hv
  rw [Real.norm_eq_abs,abs_of_pos (normal_pos h x),normal_eq]
  refine (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))).trans ?_
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hv (by norm_num)) Real.pi_pos.le))

theorem normal_log (hc : 0 < c) (hv : c ≤ v) (x t : ℝ) :
    Real.log (normal v x) + t*(-x/v) - t^2/(2*c) ≤ Real.log (normal v (x+t)) := by
  have hp := hc.trans_le hv
  have he : (Real.sqrt (Real.pi*(2*v)))⁻¹ ≠ 0 := by positivity
  rw [normal_eq,normal_eq,Real.log_mul he (Real.exp_pos _).ne',
    Real.log_mul he (Real.exp_pos _).ne',Real.log_exp,Real.log_exp]
  have ht := div_le_div_of_nonneg_left (sq_nonneg t) (show 0 < 2*c by positivity)
    (mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ 2 by norm_num))
  linarith only [ht,show -(x^2)/(2*v)+t*(-x/v)-t^2/(2*v) = -((x+t)^2)/(2*v) by ring]

#print axioms normal_log

end AxialMix
end
end Landau.Sharp
