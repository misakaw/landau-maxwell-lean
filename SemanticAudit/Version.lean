module

public import SemanticAudit.PDEBridge

@[expose] public section

/-! Recover the strong pointwise equation from the weak equation by testing against all compact smooth functions. -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Landau

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ h k : V d → ℝ} {g : V d → V d}
  {s t m : ℝ}

variable {u v : ℝ → V d → ℝ} {φ : V d → ℝ}

/-- A classical version of the density and its time derivative, before
identifying that derivative with the strong operator. -/
structure PositiveVersion (f u v : ℝ → V d → ℝ) : Prop where
  same : ∀ t : ℝ, 0 ≤ t → f t =ᵐ[volume] u t
  space : ∀ t : ℝ, 0 < t → ContDiff ℝ ∞ (u t)
  value_cont : ContinuousOn (Function.uncurry u) (Ioi (0:ℝ) ×ˢ (univ : Set (V d)))
  rate_cont : ContinuousOn (Function.uncurry v) (Ioi (0:ℝ) ×ˢ (univ : Set (V d)))
  rate : ∀ t : ℝ, 0 < t → ∀ x, HasDerivAt (fun s => u s x) (v t x) t

theorem Weak.pair_deriv (hw : Weak f f₀) (hd : 2 ≤ d)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (ht : 0 < t) :
    HasDerivAt (fun s => pairing (f s) φ) (B φ (f t)) t := by
  have he : Velocity.TimeEquation (fun s => pairing (f s) φ) (fun s => B φ (f s)) := by
    intro η hη
    obtain ⟨hi,hv⟩ := hw.equation φ hφ hc η ⟨hη.smooth,hη.compact,hη.positive⟩
    exact ⟨hi,hv⟩
  exact he.classical (hw.continuous φ hφ.continuous hc)
    ((hw.B_continuous hd hφ hc).mono Ioi_subset_Ici_self) ht

namespace PositiveVersion

theorem pairing_eq (hv : PositiveVersion f u v) (ht : 0 ≤ t) (φ : V d → ℝ) :
    pairing (u t) φ = pairing (f t) φ :=
  integral_congr_ae ((hv.same t ht).symm.mul (EventuallyEq.refl _ _))

theorem rate_pairing (hv : PositiveVersion f u v) (hw : Weak f f₀) (hd : 2 ≤ d)
    (ht : 0 < t) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    pairing (v t) φ = B φ (u t) := by
  have hd₁ := (pair_time hv.value_cont hv.rate_cont hv.rate hφ.continuous hc).1 _ ht
  have hd₂ : HasDerivAt (fun s => pairing (u s) φ) (B φ (f t)) t := by
    apply (hw.pair_deriv hd hφ hc ht).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with s hs
    exact hv.pairing_eq (le_of_lt hs) φ
  refine (hd₁.unique hd₂).trans ?_
  rw [B_measure (hw.slices _ ht.le), B_measure ((hw.slices _ ht.le).congr (hv.same t ht.le)),
    Velocity.densityMeasure_congr (hv.same t ht.le)]

theorem rate_pointwise (hv : PositiveVersion f u v) (hw : Weak f f₀) (hd : 2 ≤ d)
    (ht : 0 < t) (hc : Coefficients (u t)) : v t = strongOp (u t) := by
  have hv' : Continuous (v t) := by
    have hcont : Continuous (fun x : V d => (t,x)) := continuous_const.prodMk continuous_id
    exact continuousOn_univ.mp (hv.rate_cont.comp hcont.continuousOn
      (fun _ _ => ⟨ht,mem_univ _⟩))
  have hs : ContDiff ℝ 2 (u t) := (hv.space _ ht).of_le (by simp)
  have hf : Continuous (strongOp (u t)) :=
    continuous_finsetSum _ fun i _ => Spatial.d_cont (Spatial.flux_C1 hc hs i) i
  apply (Continuous.ae_eq_iff_eq volume hv' hf).mp
  refine ae_eq_of_integral_contDiff_smul_eq hv'.locallyIntegrable hf.locallyIntegrable ?_
  intro φ hφ hk
  have he := Spatial.strong_pairing hc ((hw.slices _ ht.le).congr (hv.same t ht.le)) hs hφ hk
  simpa only [pairing, smul_eq_mul, mul_comm (φ _)] using
    (hv.rate_pairing hw hd ht hφ hk).trans he.symm

theorem cauchy_of_coefficients (hv : PositiveVersion f u v) (hw : Weak f f₀) (hd : 2 ≤ d)
    (hA : ∀ t, 0 < t → Coefficients (u t)) : CauchyPDE u v f₀ := by
  refine ⟨(hv.same 0 le_rfl).symm.trans hw.initial,
    fun t ht => (hw.slices t ht).congr (hv.same t ht),?_,?_,
    fun t ht => (hv.space t ht).of_le (by simp),hv.value_cont,hv.rate_cont,hv.rate,
    fun t ht => congrFun (hv.rate_pointwise hw hd ht (hA t ht))⟩
  · intro T hT
    obtain ⟨C,hC⟩ := hw.locally_bounded T hT
    refine ⟨C,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    have he : energy (u t) = energy (f t) :=
      integral_congr_ae ((EventuallyEq.refl _ _).mul (hv.same t ht.1).symm)
    rw [Function.comp_apply,he]
    exact hC ⟨t,ht,rfl⟩
  · intro φ hφ hc
    have he : pairing f₀ φ = pairing (f 0) φ :=
      integral_congr_ae (hw.initial.symm.mul (EventuallyEq.refl _ _))
    rw [he]
    have hh := continuousWithinAt_Ioi_iff_Ici.mpr (hw.continuous φ hφ hc 0 le_rfl)
    apply Tendsto.congr' _ hh
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hv.pairing_eq (le_of_lt ht) φ).symm

end PositiveVersion

end
end Article
