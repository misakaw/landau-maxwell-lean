module
public import Sharp.TiltMixed28Bayes
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace TiltMixed

open Landau.Dynamics Landau.Velocity.Atom

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}

open AngleMix
variable {n : ℕ} {w : Fin n → ℝ} {X : Type*} {R g S : Fin n → X → ℝ} {x : X}

theorem product_le {a b : ℝ} (ha : 0 < a) (hb : a*b = 1) (z l u v : ℝ) :
    2*l*z*(u*v) ≤ a*z^2*u^2+b*l^2*v^2 := by
  apply le_of_mul_le_mul_left _ ha
  linarith only [sq_nonneg (a*z*u-l*v),congrArg (fun q => q*l^2*v^2) hb]

/-- A constant shift in the score may be used provided that its
pairing with the velocity is accounted for explicitly. -/
theorem Positive.velocity (h : Positive w R x) (g S : Fin n → X → ℝ) (z l c : ℝ)
    (ha : 0 < a) (hb : a*b = 1) :
    2*l*z*numerator w R (fun i u => g i u*obs w R S u) x ≤
      a*z^2*numerator w R (fun i u => (g i u)^2) x +
      b*l^2*numerator w R (fun i u => (S i u-c)^2) x -
      2*l*z*c*numerator w R g x := by
  have hb' := pos_of_mul_pos_right (hb.symm ▸ (zero_lt_one : (0:ℝ) < 1) : 0 < a*b) ha.le
  have he : 2*l*z*numerator w R (fun i u => g i u*obs w R S u) x ≤
      a*z^2*numerator w R (fun i u => (g i u)^2) x +
      b*l^2*(density w R x*(obs w R S x+c)^2) -
      2*l*z*c*numerator w R g x := by
    unfold numerator density
    simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    linarith only [mul_le_mul_of_nonneg_left
      (product_le ha hb z l (g i x) (obs w R S x+c)) (h.entry i)]
  have hm := mul_le_mul_of_nonneg_left (h.centered S c) (show 0 ≤ b*l^2 by positivity)
  linarith only [he,hm]

theorem Positive.random (h : Positive w R x) (T g S : Fin n → X → ℝ) (z l : ℝ)
    (ha : 0 < a) (hb : a*b = 1) {k d : ℝ} (hk : 0 ≤ k) (hd : 0 ≤ d)
    (he : d*(4*k) = b) :
    2*l*z*numerator w R (fun i u => T i u*noise w R g S i u) x ≤
      a*l^2*numerator w R (fun i u => (T i u)^2) x +
      d*z^2*numerator w R (square k g S) x := by
  have hh : 2*l*z*numerator w R (fun i u => T i u*noise w R g S i u) x ≤
      a*l^2*numerator w R (fun i u => (T i u)^2) x +
      b*z^2*numerator w R (fun i u => (noise w R g S i u)^2) x := by
    unfold numerator
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    linarith only [mul_le_mul_of_nonneg_left
      (product_le ha hb l z (T i x) (noise w R g S i x)) (h.entry i)]
  have hi := mul_le_mul_of_nonneg_left (h.noise_sq g S hk) (show 0 ≤ d*z^2 by positivity)
  rw [← he] at hh
  linarith only [hh,hi]

#print axioms Positive.random
#print axioms Positive.velocity

end TiltMixed

end
end Landau.Sharp
