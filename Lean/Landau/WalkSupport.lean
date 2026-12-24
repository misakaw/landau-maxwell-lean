module

public import Landau.WalkTaylor

@[expose] public section

/-! Localization of all intermediate points in the Taylor formula. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000


variable {d : ℕ} {x b v : Space d} {φ : Space d → ℝ} {C A z R : ℝ}

theorem coord_support (i : Fin d) (φ : Space d → ℝ) : tsupport (D i φ) ⊆ tsupport φ :=
  tsupport_fderiv_apply_subset ℝ (e i)

theorem second_vanish (h : arc x b v z ∉ tsupport φ) : secondArc φ x b v z = 0 := by
  have hf (i : Fin d) : D i φ (arc x b v z) = 0 := image_eq_zero_of_notMem_tsupport
    fun hx => h (coord_support i φ hx)
  have hg (i j : Fin d) : D j (D i φ) (arc x b v z) = 0 := image_eq_zero_of_notMem_tsupport
    fun hx => h (coord_support i φ (coord_support j (D i φ) hx))
  simp only [secondArc,hf,hg,along,mul_zero,Finset.sum_const_zero,add_zero]

theorem action_vanish (h : x ∉ tsupport φ) (b v : Space d) :
    localAction φ x b v 0 = 0 := by
  have hh (w : Space d) : secondArc φ x b w 0 = 0 :=
    second_vanish (by simpa [arc] using h)
  simp [localAction,hh]

theorem coeff_linear (hc : 0 ≤ C) (h : r2 b ≤ C*weight x) :
    ‖b‖ ≤ (1+Real.sqrt C * Real.sqrt (1+d)) * (1+‖x‖) := by
  have hw : Real.sqrt (weight x) ≤ Real.sqrt (1+d) * (1+‖x‖) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    rw [weight]
    nlinarith [r2_norm x,norm_nonneg x,show 0 ≤ (d:ℝ)*‖x‖ by positivity]
  have hb := (norm_coeff hc h).trans (mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg _))
  rw [add_mul,one_mul,mul_assoc (Real.sqrt C)]
  exact hb.trans (le_add_of_nonneg_left (by positivity))

theorem arc_outside (ha : 0 < A)
    (hb : ‖b‖ ≤ A*(1+‖x‖)) (hv : ‖v‖ ≤ A*(1+‖x‖))
    (hz : z ∈ Icc 0 1) (hc : z ≤ 1/(4*A)) (hx : 2*R+1 < ‖x‖) :
    R < ‖arc x b v z‖ := by
  have hn := hz.1
  have hq : z^2 ≤ z := by nlinarith [hz.2]
  have hp : z*A ≤ 1/4 := by
    rw [le_div_iff₀ (by positivity)] at hc
    linarith
  have hr := mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ 1 + ‖x‖)
  have hm : ‖arc x b v z - x‖ ≤ (1+‖x‖)/2 := by
    rw [arc,show x + z^2 • b + z • v - x = z^2 • b + z • v by abel]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hn,
      abs_of_nonneg (sq_nonneg _)]
    have h₁ := mul_le_mul hq hb (norm_nonneg _) hn
    have h₂ := mul_le_mul_of_nonneg_left hv hn
    linarith only [h₁,h₂,hr]
  have he := norm_sub_norm_le x (arc x b v z)
  rw [norm_sub_rev] at he
  linarith

theorem action_far (hφ : ∀ y ∈ tsupport φ, ‖y‖ ≤ R)
    (ha : 0 < A) (hb : ‖b‖ ≤ A*(1+‖x‖)) (hv : ‖v‖ ≤ A*(1+‖x‖))
    (hz : z ∈ Icc 0 1) (hc : z ≤ 1/(4*A)) (hx : 2*R+1 < ‖x‖) :
    localAction φ x b v z = 0 := by
  have hh (w : Space d) (hw : ‖w‖ ≤ A*(1+‖x‖)) :
      secondArc φ x b w z = 0 := second_vanish fun hy =>
    (arc_outside ha hb hw hz hc hx).not_ge (hφ _ hy)
  simp only [localAction,hh v hv,hh (-v) (by rwa [norm_neg]),add_zero,zero_div]

theorem compact_modulus {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {A : Set E} {B : Set F} {f : E × F → ℝ}
    (ha : IsCompact A) (hb : IsCompact B) (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ A, ∀ y ∈ A, dist x y < δ → ∀ v ∈ B,
      |f (x,v)-f (y,v)| ≤ ε := by
  obtain ⟨δ,hδ,hh⟩ := Metric.uniformContinuousOn_iff.mp
    ((ha.prod hb).uniformContinuousOn_of_continuous hf.continuousOn) ε he
  refine ⟨δ,hδ,fun x hx y hy hz v hv => ?_⟩
  have hdist : dist (x,v) (y,v) < δ := by simpa [Prod.dist_eq,hδ] using hz
  simpa only [Real.dist_eq] using (hh (x,v) ⟨hx,hv⟩ (y,v) ⟨hy,hv⟩ hdist).le

end
end Landau.Velocity.Walk
