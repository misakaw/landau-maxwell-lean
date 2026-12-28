module
public import Sharp.SpeedAssembly
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Speed

variable {g k H : ℝ}

def bound (μ : Measure (Space d)) (i : Fin d) (g t H k : ℝ) :=
  diffusivity μ i/t - 1+4*t +
    H*(g^2+g/order d+((3*g+1/order d)/2+3*relaxationRate d/4)/order d) +
    relaxationRate d/4*(k+2*g*t/(d:ℝ))

theorem integral_bound (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (hg : 0 ≤ g) (i : Fin d) (hH : 0 ≤ H) (hi : diagonal μ i-1 ≤ H)
    (hk : ∀ x ∈ Icc (0:ℝ) 1, 2*t*(clockRootD μ i t x)^2 ≤ relaxationRate d*x/2*k)
    (J : Fin d → ℝ → ℝ) (hJ : ∀ j, IntervalIntegrable (J j) volume 0 1)
    (he : ∀ j x, J j x = 2*Real.exp (2*g*t*(x-1))*
      (((1/(2*Real.sqrt t)+g*(x-1)*Real.sqrt t)*Real.sqrt (prescribed μ (t*x) j)+
        Real.sqrt t*clockRootD μ j t x)^2 +
        (x-1)*prescribed μ (t*x) j/(2*order d))) :
    clockSpeedSq μ t / (d:ℝ) +
      Real.exp (-2*g*t)*(g^2-1/(2*order d*t))*(diagonal μ i-1) +
      (∫ x in (0:ℝ)..1, J i x - (∑ j, J j x)/(d:ℝ)) ≤ bound μ i g t H k := by
  let C := Real.exp (-2*g*t)*(g^2-1/(2*order d*t))*(diagonal μ i-1)
  let F := fun x : ℝ => clockEnergy μ t x / d + C + (J i x - (∑ j, J j x)/(d:ℝ))
  have hu := (clockEnergy_int hd hs ht).div_const (d:ℝ)
  have hv : IntervalIntegrable (fun x => ∑ j, J j x) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (integrable_finsetSum _ (fun j _ =>
        (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp (hJ j)))
  have hw := (hJ i).sub (hv.div_const (d:ℝ))
  have hf : IntervalIntegrable F volume 0 1 :=
    (hu.add intervalIntegrable_const).add hw
  have hb : IntervalIntegrable (budget μ i g t H k) volume 0 1 :=
    Continuous.intervalIntegrable (by unfold budget ceiling;fun_prop) _ _
  have h := intervalIntegral.integral_mono_on zero_le_one hf hb (fun x hx => by
    dsimp only [F,C]
    rw [raw_repr hd hs ht hx.1 i (J := fun j => J j x) (g := g) (fun j => he j x)]
    exact budget_bound hd hs ht hx hg i hH hi (hk x hx))
  rw [budget_integral] at h
  unfold F at h
  rw [intervalIntegral.integral_add (hu.add intervalIntegrable_const) hw,
    intervalIntegral.integral_add hu intervalIntegrable_const,intervalIntegral.integral_const,
    intervalIntegral.integral_div,sub_zero,one_smul] at h
  exact h

#print axioms integral_bound

end Speed

end
end Landau.Sharp
