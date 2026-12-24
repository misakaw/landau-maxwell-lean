module

public import Landau.WalkCoupling

@[expose] public section

/-! Uniform approximation of compact continuous observations by the coupling. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000



variable {d : ℕ} {U V : System d} {C δ ε η K : ℝ} {φ : Space d → ℝ}

theorem compact_test_modulus (hφ : Continuous φ) (hc : HasCompactSupport φ) (he : 0 < ε) :
    ∃ K > 0, ∀ x y : Space d, |φ x-φ y| ≤ ε + K * r2 (x-y) := by
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp (hc.uniformContinuous_of_continuous hφ) ε he
  obtain ⟨B,hb⟩ := hc.exists_bound_of_continuous hφ
  let K := (2*|B|+1)/δ^2
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K,hk,fun x y => ?_⟩
  rcases lt_or_ge (dist x y) δ with hl|hl
  · have hh := hu hl
    rw [Real.dist_eq] at hh
    exact hh.le.trans (le_add_of_nonneg_right (mul_nonneg hk.le (r2_nonneg _)))
  have hz : δ^2 ≤ r2 (x-y) := by
    rw [dist_eq_norm] at hl
    exact (pow_le_pow_left₀ hδ.le hl 2).trans (norm_sq _)
  have hh : 2*|B|+1 ≤ K*r2 (x-y) := by
    convert mul_le_mul_of_nonneg_left hz hk.le using 1
    unfold K
    field_simp
  have ha := abs_sub_le (φ x) 0 (φ y)
  rw [sub_zero,zero_sub,abs_neg] at ha
  have h₁ := hb x
  have h₂ := hb y
  rw [Real.norm_eq_abs] at h₁ h₂
  linarith [le_abs_self B]

theorem integral_gap {X : Type*} [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m]
    {f g V : X → ℝ} {B : ℝ} (hf : Integrable f m) (hg : Integrable g m) (hv : Integrable V m)
    (hk : 0 ≤ K) (h : ∀ x, |f x - g x| ≤ ε + K*V x) (hb : (∫ x, V x ∂m) ≤ B) :
    |(∫ x, f x ∂m) - ∫ x, g x ∂m| ≤ ε + K*B := by
  rw [← integral_sub hf hg]
  have hh := (abs_integral_le_integral_abs (μ := m) (f := fun x => f x-g x)).trans
    (integral_mono (hf.sub' hg).abs ((integrable_const ε).add (hv.const_mul K)) h)
  simp only [Pi.add_apply] at hh
  rw [integral_add (integrable_const ε) (hv.const_mul K),integral_const_mul,
    integral_const] at hh
  simpa using hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb hk))

theorem System.Near.test [NeZero d] (h : U.Near V C η) (hg : U.Growth C 1) (hp : 0 ≤ η)
    (hδ : 0 ≤ δ) (hs : δ ≤ 1) {k : ℕ} (hn : k*δ ≤ 1)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hk : 0 ≤ K)
    (hu : ∀ x y, |φ x-φ y| ≤ ε + K * r2 (x-y)) :
    |pairing (U.law (Measure.dirac 0) δ k) φ - pairing (V.law (Measure.dirac 0) δ k) φ| ≤
      ε + K*(Real.exp (4+3*C) * η) := by
  let m := coupling U V δ k
  let _ := coupling_prob U V δ k
  have hi (f : Couple d → Space d) (hf : Measurable f) : Integrable (fun z => φ (f z)) m := by
    exact (integrable_map_measure hφ.aestronglyMeasurable hf.aemeasurable).mp
      (hφ.integrable_of_hasCompactSupport hc)
  obtain ⟨hv,hb⟩ := h.penalty_bound hg hp hδ hs hn
  unfold pairing
  rw [← marginal_fst U V,← marginal_snd U V,
    integral_map measurable_fst.aemeasurable hφ.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hφ.aestronglyMeasurable]
  exact integral_gap m (hi _ measurable_fst) (hi _ measurable_snd) hv hk
    (fun z => (hu z.1 z.2).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg hp (weight_pos _).le)) hk))) hb

end
end Landau.Velocity.Walk
