module
public import Sharp.Intrinsic29Slopes
public import Mathlib.Tactic.LinearCombination
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Intrinsic

variable {j s t u v h a b l ξ m : ℝ}

def weight (t u v : ℝ) := Real.exp (-2*(t-v))-Real.exp (-2*(t-u))
def drift (j t u v : ℝ) :=
  (Real.exp (-2*t-(2+4*j)*u)-Real.exp (-2*t-(2+4*j)*v))/(1+2*j)

def attenuation (j u h : ℝ) := -4*(1+j)*u-2*h
def kick (j u h : ℝ) :=
  Real.exp (attenuation j u h)*exprel (-2*(1+2*j)*h)

theorem weight_eq (t u v : ℝ) :
    weight t u v = Real.exp (-2*(t-v))*(2*(v-u))*exprel (-2*(v-u)) := by
  have he : Real.exp (-2*(t-u)) = Real.exp (-2*(t-v))*Real.exp (-2*(v-u)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [weight,he]
  linear_combination Real.exp (-2*(t-v)) * (exp_sub (-2*(v-u)))

theorem drift_eq (hj : 0 < 1+2*j) (t u v : ℝ) :
    drift j t u v = Real.exp (-2*(t-v))*(2*(v-u))*kick j u (v-u) := by
  let a := Real.exp (-2*(t-v))
  let b := Real.exp (attenuation j u (v-u))
  have he : Real.exp (-2*t-(2+4*j)*u) = a*b := by
    unfold a b
    rw [← Real.exp_add]
    unfold attenuation
    congr 1
    ring
  have hf : Real.exp (-2*t-(2+4*j)*v) = a*b*Real.exp (-2*(1+2*j)*(v-u)) := by
    rw [← he,← Real.exp_add]
    congr 1
    ring
  rw [drift,he,hf,div_eq_iff hj.ne']
  change a*b-a*b*_ = a*(2*(v-u))*(b*exprel _)*_
  linear_combination a*b * (exp_sub (-2*(1+2*j)*(v-u)))

/-- a and b are the exact divided increments 2h/s and 2u/s.
The polynomial arrangement removes the cancellation in the hot heat. -/
def hotPart (j l m u h a b : ℝ) :=
  -a*exprel₂ (-2*h) + (a+2*(1+j)*b)*exprel (attenuation j u h) +
    Real.exp (attenuation j u h)*(1+2*j)*a*exprel₂ (-2*(1+2*j)*h) +
    l*m*kick j u h

theorem hotPart_eq (ha : s*a = 2*h) (hb : s*b = 2*u) (hm : s*m = ξ) (j l : ℝ) :
    s * hotPart j l m u h a b =
    exprel (-2*h)-(1-l*ξ)*kick j u h := by
  have he : s*(a+2*(1+j)*b) = -attenuation j u h := by
    unfold attenuation
    linear_combination ha + 2*(1+j)*hb
  have h₁ : s*(-a*exprel₂ (-2*h)) = exprel (-2*h)-1 := by
    rw [← mul_assoc,mul_neg,ha,← neg_mul,rel_sub]
  have h₂ : s*((a+2*(1+j)*b)*exprel (attenuation j u h)) =
      1-Real.exp (attenuation j u h) := by
    rw [← mul_assoc,he,neg_mul,exp_sub]
    ring
  have h₃ : s*(Real.exp (attenuation j u h)*(1+2*j)*a*exprel₂ (-2*(1+2*j)*h)) =
      Real.exp (attenuation j u h)-kick j u h := by
    rw [kick]
    linear_combination Real.exp (attenuation j u h)*(1+2*j)*exprel₂ (-2*(1+2*j)*h)*ha -
      Real.exp (attenuation j u h)*(rel_sub (-2*(1+2*j)*h))
  rw [hotPart,mul_add,mul_add,mul_add,h₁,h₂,h₃]
  linear_combination l*kick j u h*hm

#print axioms weight_eq
#print axioms drift_eq
#print axioms hotPart_eq

end Intrinsic
end
end Landau.Sharp
