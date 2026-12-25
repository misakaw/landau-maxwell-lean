module
public import Sharp.CoordinateContinuity
public import Sharp.CoordinateTransport
public import Sharp.CoordinateEnvelope
public import Landau.DynamicsCore
public import Landau.FlowDecay
@[expose] public section
namespace Landau.Velocity
open MeasureTheory Set Filter Topology Angular
open scoped ContDiff Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {d : ℕ} {ν : Curve d} {r s a b : ℝ}
  {U : Path d} {M : ℝ → Fin d → ℝ} (i : Fin d)


theorem MomentFlow.coordinate_ac_of_cont (h : MomentFlow ν) (hrs : Rescaling r s)
    (ha : 0 ≤ a) (hab : a ≤ b)
    (he : ContinuousOn (axisEnergy (flowLog ν r s) i) (window a b))
    (hr : ContinuousOn (axisTime (flowCoeff ν r s) (flowLog ν r s) i) (window a b))
    (hc : ContinuousOn (axisSource (flowCoeff ν r s) (flowLog ν r s) i) (window a b)) :
    AbsolutelyContinuousOnInterval (fun t => info (flowLog ν r s t) i) a b ∧
      ∀ᵐ t : ℝ, t ∈ Icc a b → deriv (fun x => info (flowLog ν r s x) i) t =
        axisIntegral (flowCoeff ν r s) (flowLog ν r s) i t := by
  have hf := h.smoothed (b := b) hrs ha
  have h₁ := (Envelope.score ν r i hrs.2.1).enlarge.dressed
    h.toNormalizedWeak hrs.2.1 ha (b := b) he
  have h₂ : Integrable (axisSource (flowCoeff ν r s) (flowLog ν r s) i) (slab a b) := by
    have hb := Envelope.axis_bound i ν r hrs.2.1 (h.allowed hrs)
    unfold axisSource at hc ⊢
    simp only [neg_mul,← mul_neg] at hc ⊢
    exact hb.dressed h.toNormalizedWeak hrs.2.1 ha hc
  have ht := hf.axis_transport i he hr hc h₁ h₂
  apply Landau.Dynamics.balance_derivative hab _ _ _
    (fun t hx => hf.axis_balance i ht hx)
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr h₂.integral_prod_left

theorem MomentFlow.score_product_mem (h : MomentFlow ν) (hrs : Rescaling r s)
    {t : ℝ} (ht : 0 ≤ t) (j : Fin d) :
    MemLp (fun x => D i (flowLog ν r s t) x * D j (flowLog ν r s t) x)
      2 (law (flowLog ν r s t)) := by
  have hu := (h.prepared r hrs.2.1 ht).smooth
  exact (Envelope.score_product ν r i j hrs.2.1).enlarge.square_mem ht
    (h.normal t ht) hrs.2.1 ((smooth_D i hu).continuous.mul (smooth_D j hu).continuous)

/-- Absolute continuity and the a.e. derivative on the actual Gaussian
regularization, including when the left endpoint is zero. -/
theorem MomentFlow.coordinate_ac (h : MomentFlow ν) (hrs : Rescaling r s)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (fun t => info (flowLog ν r s t) i) a b ∧
      ∀ᵐ t : ℝ, t ∈ Icc a b → deriv (fun x => info (flowLog ν r s x) i) t =
        axisIntegral (flowCoeff ν r s) (flowLog ν r s) i t := by
  have hw : window (d := d) a b ⊆ Ici (0:ℝ) ×ˢ univ :=
    prod_mono (fun _ ht => ha.trans ht.1) Subset.rfl
  have hu := h.joint_log r hrs.2.1
  have hm : ∀ j, ContinuousOn (fun t => flowCoeff ν r s t j) (Ici 0) := h.coeff_continuous
  exact h.coordinate_ac_of_cont i hrs ha hab ((hu.coordinate_energy_cont hm i).mono hw)
    ((hu.coordinate_rate_cont hm i).mono hw) ((hu.coordinate_source_cont hm i).mono hw)

#print axioms MomentFlow.coordinate_ac
#print axioms MomentFlow.coordinate_ac_of_cont
#print axioms MomentFlow.score_product_mem

end
end Landau.Velocity
