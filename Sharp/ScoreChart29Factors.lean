module
public import Sharp.ScoreChart29Units
public import Sharp.ShadowLaw29Rates
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace ScoreChart
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open ShadowLaw (unscale coldScale hotScale coldScale_pos hotScale_pos input)
open Tangent (side)
open scoped Matrix BigOperators NNReal
variable {q : ℕ} {k i : Fin (q+1)} {x v y : Space (q+1)}
  {z w : Space q} {a b c l s t : ℝ}
open Dual.SplitHeat.BeamModel (beta)
variable {S j D B : ℝ}

structure Units (q : ℕ) (a c S : ℝ) : Prop where
  dim : 0 < q
  pos : 0 < S
  width : factor q a ^ 2 = 2/S
  floor : 2*(q:ℝ) ≤ c

theorem units (hq : 0 < q) (hc : 0 ≤ c) (k : Fin (q+1)) (b : ℝ) (x : Space (q+1)) :
    Units q (input k b x k) (Tangent.floorVar q c) (1+beta (q+1)*b^2) := by
  have hb := Tangent.base_pos hq
  have hs : 0 < 1+beta (q+1)*b^2 := by rw [ShadowLaw.beta_eq]; positivity
  refine ⟨hq,hs,?_,?_⟩
  · have he : Tangent.width q (input k b x k) = Tangent.base q*(1+beta (q+1)*b^2) := by
      rw [Tangent.width,ShadowLaw.input_hot,mul_pow,Real.sq_sqrt hb.le,ShadowLaw.beta_eq]
      ring
    rw [factor_sq hq,he]
    field_simp
  rw [Tangent.floorVar_val hq hc]
  exact le_add_of_nonneg_right (by positivity)

theorem Units.positive (h : Units q a c S) : 0 < c := by
  have := h.dim
  exact lt_of_lt_of_le (by positivity) h.floor

theorem Units.inverse (h : Units q a c S) :
    factor q a * Real.sqrt (S/2) = 1 := by
  have hp := factor_pos h.dim a
  have hs := h.pos
  apply (sq_eq_sq₀ (by positivity) zero_le_one).mp
  rw [mul_pow,h.width,Real.sq_sqrt (by positivity)]
  field_simp

theorem cost_scalar {Q C X : ℝ} (hq : 0 < Q) (hs : 0 < S) (hc : 2*Q ≤ C) (hb : 0 ≤ B) :
    (2*Q)*((10/3)/C^3*((2/S/3*X)^2+8*(2/S*B)/45)) ≤
      (10/3)*((1/Q)/S)^2*(X^2/9+4*S/45*B) := by
  have hw : (10/3)/C^3 ≤ (10/3)/(2*Q)^3 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ (by positivity) hc 3)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw (by positivity))
    (by positivity)).trans (le_of_eq ?_)
  field_simp
  ring

def charge (q : ℕ) (S A B : ℝ) :=
  (10/3)*(beta (q+1)/S)^2*(A/9+4*S/45*B)

theorem Units.convert (h : Units q a c S) (X : ℝ) (hb : 0 ≤ B) :
    dilation q^2*((10/3)/c^3*((factor q a^2/3*X)^2+8*(factor q a^2*B)/45)) ≤
      charge q S (X^2) B := by
  rw [dilation_sq h.dim,h.width,charge,ShadowLaw.beta_eq]
  exact cost_scalar (by exact_mod_cast h.dim) h.pos h.floor hb

#print axioms units
#print axioms Units.convert

end ScoreChart
end
end Landau.Sharp
