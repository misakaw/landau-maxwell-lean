module
public import Sharp.SpeedBlend
public import Sharp.SpeedTerm
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Speed

variable {g x H k : ℝ}

def raw (μ : Measure (Space d)) (i : Fin d) (g t x : ℝ) :=
  Real.exp (2*t*(x-1))/t + (diagonal μ i-1)*
    (regular (order d) g (relaxationRate d) t x - 1/(order d*t)) +
      remainder μ i g t x

def budget (μ : Measure (Space d)) (i : Fin d) (g t H k x : ℝ) :=
  diffusivity μ i/t - 2*(1-x)+4*t + H*ceiling (order d) g (relaxationRate d) x +
    relaxationRate d*x/2*(k+2*g*t/(d:ℝ))

theorem budget_bound (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (hx : x ∈ Icc (0:ℝ) 1) (hg : 0 ≤ g) (i : Fin d)
    (hH : 0 ≤ H) (hi : diagonal μ i-1 ≤ H)
    (hk : 2*t*(clockRootD μ i t x)^2 ≤ relaxationRate d*x/2*k) :
    raw μ i g t x ≤ budget μ i g t H k x := by
  have hq := order_pos hd
  have hL := relaxationRate_pos hd
  have ha := regular_bounds hq hg hL.le ht hx
  have he : diffusivity μ i/t = 1/t - (diagonal μ i-1)*(1/(order d*t)) := by
    rw [diffusivity]
    field_simp
    unfold order
    ring
  rw [raw,budget,he]
  linarith only [free_heat ht hx, mul_le_mul hi ha.2 ha.1 hH,
    remainder_bound hd hs ht hx hg i hk]

theorem affine_integral (a b : ℝ) :
    (∫ x in (0:ℝ)..1, a*x+b) = a/2+b := by
  let F := fun x : ℝ => x^2*(a/2)+x*b
  have hf (x : ℝ) : HasDerivAt F (a*x+b) x := by
    apply ((((hasDerivAt_id' x).pow 2).mul_const (a/2)).add
      ((hasDerivAt_id' x).mul_const b)).congr_deriv
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [F]

theorem budget_integral (μ : Measure (Space d)) (i : Fin d) (g t H k : ℝ) :
    (∫ x in (0:ℝ)..1, budget μ i g t H k x) =
      diffusivity μ i/t - 1+4*t +
        H*(g^2+g/order d+((3*g+1/order d)/2+3*relaxationRate d/4)/order d) +
        relaxationRate d/4*(k+2*g*t/(d:ℝ)) := by
  let a := budget μ i g t H k 1 - budget μ i g t H k 0
  let b := budget μ i g t H k 0
  have he : budget μ i g t H k = fun x => a*x+b := by
    funext x
    unfold a b budget ceiling
    ring
  rw [he,affine_integral]
  unfold a b budget ceiling
  ring

#print axioms budget_bound
#print axioms budget_integral

end Speed

end
end Landau.Sharp
