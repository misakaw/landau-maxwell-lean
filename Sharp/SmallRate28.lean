module
public import Sharp.SmallKinematic28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Small

variable {e : Fin d} {ρ : Measure (Space d)}

def axisOffer (μ : Measure (Space d)) (e : Fin d) (t : ℝ) (i : Fin d) :=
  charge (clockVar μ t i) (clockVarHalf μ t i)
    (motion μ i (clockAxisG d) t (order d)
      (if i = e then ratio d (diffusivity μ e) t else 1))
    (upper d e (diffusivity μ e) t i)

def scaledOffer (μ : Measure (Space d)) (e : Fin d) (t : ℝ) :=
  (Real.exp (2*t)-1) * ∑ i, axisOffer μ e t i

theorem offer_transfer (hm : ∀ i, diagonal ρ i = diagonal μ i) (e : Fin d) (t : ℝ) :
    scaledOffer ρ e t = scaledOffer μ e t := by
  unfold scaledOffer axisOffer motion Speed.bound clockVar clockVarHalf clockTemp diffusivity
  simp only [hm]

theorem minimum_transfer (hm : ∀ i, diagonal ρ i = diagonal μ i)
    (hδ : MinDiffusion μ (diffusivity μ e)) : MinDiffusion ρ (diffusivity ρ e) := by
  unfold MinDiffusion diffusivity at *
  simpa only [hm] using hδ

theorem price_le_offer (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (hδ : MinDiffusion μ (diffusivity μ e)) :
    clockPrice hd hs t (chordInfo μ (diffusivity μ e) ((d:ℝ)/order d) t)
      (clockProjection μ t) ≤ ∑ i, axisOffer μ e t i := by
  rw [clock_price_min hd hs ht]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold axisOffer
  apply mono _ (upper_majorizes hd hs ht hδ rfl i)
  unfold motion
  refine sub_le_sub ?_ le_rfl
  split
  · next hi =>
    subst i
    exact Speed.clock_axis_bound_hot hd hs ht e rfl hδ.2.1
  exact Speed.clock_axis_bound_cold hd hs ht i

theorem scale_price_le_offer (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (hδ : MinDiffusion μ (diffusivity μ e))
    (hb : dissipationAt ν t ≤ clockPrice hd hs t
      (chordInfo μ (diffusivity μ e) ((d:ℝ)/order d) t) (clockProjection μ t)) :
    ScaledD ν t ≤ scaledOffer μ e t := by
  exact mul_le_mul_of_nonneg_left (hb.trans (price_le_offer hd hs ht hδ))
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity)))

#print axioms offer_transfer
#print axioms price_le_offer
#print axioms scale_price_le_offer

end Small

end
end Landau.Sharp
