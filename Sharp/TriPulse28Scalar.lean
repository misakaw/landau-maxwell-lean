module
public import Sharp.Pulse28Flip
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriPulse
open Landau.Velocity.Atom Landau.Dynamics

variable {h q δ η t θ : ℝ}

/-- The signed step changes the phase by h p ± √h z. This is the difference
quotient of its mean, continued to h = 0 without division by h. -/
def pairedRate (h w p z : ℝ) : ℂ :=
  Pulse.wave w * ((p:ℂ) * Pulse.spin (h*p) -
    Pulse.wave (h*p) * (z^2/2*Real.sinc (Real.sqrt h*z/2)^2 : ℝ))

theorem paired (hh : 0 ≤ h) (w p z : ℝ) :
    (Pulse.wave (w+h*p-Real.sqrt h*z)+Pulse.wave (w+h*p+Real.sqrt h*z))/2 =
      Pulse.wave w + (h:ℂ)*pairedRate h w p z := by
  have hc : (h:ℂ)*(z^2/2*Real.sinc (Real.sqrt h*z/2)^2 : ℝ) =
      1 - (Real.cos (Real.sqrt h*z) : ℂ) := by
    have he : h * (z^2/2*Real.sinc (Real.sqrt h*z/2)^2) = 1-Real.cos (Real.sqrt h*z) := by
      have he := Pulse.cos_diff (Real.sqrt h*z)
      rw [mul_pow,Real.sq_sqrt hh] at he
      linarith only [he]
    exact_mod_cast he
  have ht := Pulse.mul_spin (h*p)
  rw [Complex.ofReal_mul] at ht
  rw [Pulse.wave_cos,pairedRate]
  linear_combination -(Pulse.wave w)*ht + Pulse.wave w*Pulse.wave (h*p)*hc

theorem paired_zero (w p z : ℝ) :
    pairedRate 0 w p z = Pulse.wave w * ((p:ℂ)*Complex.I-(z:ℂ)^2/2) := by
  simp [pairedRate]

theorem paired_bound (h w p z : ℝ) : ‖pairedRate h w p z‖ ≤ |p|+z^2/2 := by
  rw [pairedRate,norm_mul,Pulse.wave_norm,one_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_mul,Pulse.wave_norm,one_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ z^2/2),abs_pow]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Pulse.spin_bound _))
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)))

attribute [local fun_prop] Pulse.cont_spin Pulse.wave_cont Real.continuous_sinc

theorem paired_cont {E : Type*} [TopologicalSpace E] {a w p z : E → ℝ}
    (ha : Continuous a) (hw : Continuous w) (hp : Continuous p) (hz : Continuous z) :
    Continuous (fun u => pairedRate (a u) (w u) (p u) (z u)) := by
  unfold pairedRate
  fun_prop

#print axioms paired
#print axioms paired_bound

end TriPulse
end
end Landau.Sharp
