module

public import Landau.Joint

@[expose] public section

/-!
# Mixed derivatives without an extra time-regularity hypothesis

We first integrate the scalar PDE on a compact time interval, then
differentiate the finite time integral in velocity, and apply the FTC
again. In particular no mixed time-space derivative is postulated.
-/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {d : ℕ} {U V : Path d} {a b t : ℝ} (i : Fin d) (x : Space d)

namespace Joint
variable (h : Joint (Ici 0) V)
include h

theorem at_space : ContinuousOn (fun s => V s x) (Ici 0) :=
  h.cont.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ ht => ⟨ht,mem_univ _⟩)

theorem derive_integral (ha : 0 ≤ a) :
    D i (fun y => ∫ s in Icc a b, V s y) x = ∫ s in Icc a b, D i (V s) x := by
  have hs : MapsTo (Prod.swap : Space d × ℝ → Phase d) (univ ×ˢ Icc a b) (Ici 0 ×ˢ univ) :=
    fun _ hz => ⟨ha.trans hz.2.1,mem_univ _⟩
  have hh := hasFDerivAt_integral_of_continuousOn_fderiv
    (μ := volume) (𝕜 := ℝ) (x₀ := x) (F := fun y s => V s y)
    (u := univ) (k := Icc a b) (s := Icc a b)
    univ_mem isCompact_Icc measurableSet_Icc (by finiteness) Subset.rfl
    (h.cont.comp continuous_swap.continuousOn hs)
    (fun s ht => (h.smooth s (ha.trans ht.1)).differentiable (by simp) |>.differentiableOn)
    (h.fderiv_cont.comp continuous_swap.continuousOn hs)
  have hh' : ContinuousOn (fun s => fderiv ℝ (V s) x) (Icc a b) :=
    h.fderiv_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht => ⟨ha.trans ht.1,mem_univ _⟩)
  unfold D
  rw [hh.fderiv,ContinuousLinearMap.integral_apply (hh'.integrableOn_compact isCompact_Icc)]

end Joint

structure TimePair (U V : Path d) : Prop where
  base : Joint (Ici 0) U
  speed : Joint (Ici 0) V
  evolution : ∀ x t, 0 < t → HasDerivAt (fun s => U s x) (V t x) t

namespace TimePair
variable (h : TimePair U V)
include h

theorem increment (ha : 0 ≤ a) (hab : a ≤ b) :
    U b x - U a x = ∫ s in Icc a b, V s x := by
  have hs : Icc a b ⊆ Ici 0 := fun _ ht => ha.trans ht.1
  have hi := ((h.speed.at_space x).mono hs).intervalIntegrable_of_Icc (μ := volume) hab
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    ((h.base.at_space x).mono hs) (fun t ht => h.evolution x t (ha.trans_lt ht.1)) hi).symm

theorem partial_increment (ha : 0 ≤ a) (hab : a ≤ b) :
    D i (U b) x - D i (U a) x = ∫ s in Icc a b, D i (V s) x := by
  rw [← D_sub i x (h.base.smooth b (ha.trans hab)) (h.base.smooth a ha)]
  rw [show (fun y => U b y-U a y) = fun y => ∫ s in Icc a b, V s y from
    funext fun y => h.increment y ha hab,h.speed.derive_integral i x ha]

theorem partial_time (ht : 0 < t) :
    HasDerivAt (fun z => D i (U z) x) (D i (V t) x) t := by
  have ha := half_pos ht
  have ht' := half_lt_self ht
  have hc := (h.speed.partialD i).at_space x
  have hs : Icc (t/2) t ⊆ Ici 0 := fun _ hx => ha.le.trans hx.1
  have hi := (hc.mono hs).intervalIntegrable_of_Icc (μ := volume) ht'.le
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    ((hc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (hc.continuousAt (Ici_mem_nhds ht))
  apply (hd.add_const (D i (U (t/2)) x)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht'] with z hz
  have hz' : t/2 ≤ z := le_of_lt hz
  rw [intervalIntegral.integral_of_le hz',← integral_Icc_eq_integral_Ioc,
    ← h.partial_increment i x ha.le hz',sub_add_cancel]

theorem X_time (c : Channel d) (ht : 0 < t) :
    HasDerivAt (fun s => X c (U s) x) (X c (V t) x) t := by
  rcases c with k|⟨k,l⟩
  · exact h.partial_time k x ht
  · exact ((h.partial_time l x ht).const_mul (x k)).sub ((h.partial_time k x ht).const_mul (x l))

end TimePair

def logSpeed (M : ℝ → Fin d → ℝ) (U : Path d) (t : ℝ) := logRate (fieldWeights M t) (U t)

namespace MomentFlow
variable {ν : Curve d} {r s : ℝ} (h : MomentFlow ν) (hrs : Rescaling r s)
include h hrs

theorem log_pair :
    TimePair (flowLog ν r s) (logSpeed (flowCoeff ν r s) (flowLog ν r s)) := by
  have hu := h.joint_log r hrs.2.1
  refine ⟨hu,hu.logRate_cont (fieldWeights_cont h.coeff_continuous),?_⟩
  intro y t ht
  let _ := (h.normal t ht.le).prob
  have hp : flowDensity ν r s t y ≠ 0 := (mix_pos _ _ _ hrs.2.1).ne'
  have hd := (h.density_deriv y hrs ht).log hp
  have he : Real.exp ∘ (flowLog ν r s t) = flowDensity ν r s t :=
    funext fun x => exp_logMix _ _ hrs.2.1 x
  have hv := logRate_equation (fieldWeights (flowCoeff ν r s) t) y (hu.smooth t ht.le)
  change generator _ (Real.exp ∘ (flowLog ν r s t)) y =
    (Real.exp ∘ (flowLog ν r s t)) y * _ at hv
  rw [he] at hv
  have h₀ : flowRhs ν r s t y / flowDensity ν r s t y =
      logSpeed (flowCoeff ν r s) (flowLog ν r s) t y := by
    unfold flowRhs logSpeed
    rw [hv,mul_div_cancel_left₀ _ hp]
  rw [h₀] at hd
  exact hd

end MomentFlow
end
end Landau.Velocity
