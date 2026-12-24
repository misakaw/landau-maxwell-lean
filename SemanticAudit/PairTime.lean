module

public import SemanticAudit.Source
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

namespace Article

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

theorem pair_time {d : ℕ} {f g : ℝ → V d → ℝ} {φ : V d → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Ioi (0 : ℝ) ×ˢ (univ : Set (V d))))
    (hg : ContinuousOn (Function.uncurry g) (Ioi (0 : ℝ) ×ˢ (univ : Set (V d))))
    (hd : ∀ t : ℝ, 0 < t → ∀ x, HasDerivAt (fun u => f u x) (g t x) t)
    (hφ : Continuous φ) (hk : HasCompactSupport φ) :
    (∀ t, 0 < t → HasDerivAt (fun u => pairing (f u) φ) (pairing (g t) φ) t) ∧
      ContinuousOn (fun u => pairing (g u) φ) (Ioi 0) := by
  have hsliceF : ∀ u, 0 < u → Continuous (fun x => f u x) := by
    intro u hu
    have hmap : Continuous (fun x : V d => (u, x)) := by fun_prop
    have hmap' : ContinuousOn (fun x : V d => (u, x)) univ := hmap.continuousOn
    have h := hf.comp hmap' (fun x _ =>
      ⟨(show u ∈ Ioi (0 : ℝ) from hu), mem_univ x⟩)
    exact continuousOn_univ.mp h
  have hsliceG : ∀ u, 0 < u → Continuous (fun x => g u x) := by
    intro u hu
    have hmap : Continuous (fun x : V d => (u, x)) := by fun_prop
    have hmap' : ContinuousOn (fun x : V d => (u, x)) univ := hmap.continuousOn
    have h := hg.comp hmap' (fun x _ =>
      ⟨(show u ∈ Ioi (0 : ℝ) from hu), mem_univ x⟩)
    exact continuousOn_univ.mp h
  have hcontF : ∀ u, 0 < u → Continuous (fun x => f u x * φ x) := by
    intro u hu
    exact (hsliceF u hu).mul hφ
  have hcontG : ∀ u, 0 < u → Continuous (fun x => g u x * φ x) := by
    intro u hu
    exact (hsliceG u hu).mul hφ
  have hFint : ∀ u, 0 < u → Integrable (fun x => f u x * φ x) := by
    intro u hu
    exact (hcontF u hu).integrable_of_hasCompactSupport hk.mul_left
  have hGint : ∀ u, 0 < u → Integrable (fun x => g u x * φ x) := by
    intro u hu
    exact (hcontG u hu).integrable_of_hasCompactSupport hk.mul_left
  have hGpair_cont : ContinuousOn (fun u => pairing (g u) φ) (Ioi 0) := by
    have hprod : ContinuousOn
        (Function.uncurry (fun u x => g u x * φ x))
        (Ioi (0 : ℝ) ×ˢ (univ : Set (V d))) := by
      exact hg.mul (hφ.comp continuous_snd).continuousOn
    have hzero : ∀ u x, u ∈ Ioi (0 : ℝ) → x ∉ tsupport φ →
        g u x * φ x = 0 := by
      intro u x hu hx
      simp [image_eq_zero_of_notMem_tsupport hx]
    simpa [pairing] using
      (continuousOn_integral_of_compact_support
        (μ := volume) (s := Ioi (0 : ℝ)) (k := tsupport φ) hk hprod hzero)
  refine ⟨?_, hGpair_cont⟩
  intro t ht
  let s : Set ℝ := Metric.ball t (t / 2)
  have hs : s ∈ 𝓝 t := by
    simpa [s] using (Metric.ball_mem_nhds t (by positivity))
  have hball : ∀ u ∈ s, u ∈ Icc (t / 2) (2 * t) := by
    intro u hu
    have hu' : |u - t| < t / 2 := by
      simpa [s, Real.dist_eq, abs_sub_comm] using hu
    have hbounds := abs_lt.mp hu'
    constructor <;> nlinarith [ht]
  have hK : IsCompact (Icc (t / 2) (2 * t) ×ˢ tsupport φ) :=
    isCompact_Icc.prod hk
  have hKsub : Icc (t / 2) (2 * t) ×ˢ tsupport φ ⊆
      Ioi (0 : ℝ) ×ˢ (univ : Set (V d)) := by
    rintro ⟨u, x⟩ ⟨hu, hx⟩
    change u ∈ Icc (t / 2) (2 * t) at hu
    exact ⟨lt_of_lt_of_le (by positivity) hu.1, mem_univ x⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hg.mono hKsub)
  have hφint : Integrable φ := hφ.integrable_of_hasCompactSupport hk
  have hbound_int : Integrable (fun x => C * ‖φ x‖) := by
    simpa using hφint.norm.const_mul C
  have hDiffInt : HasDerivAt
      (fun u => ∫ x, f u x * φ x) (∫ x, g t x * φ x) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun u x => f u x * φ x) (F' := fun u x => g u x * φ x)
      (bound := fun x => C * ‖φ x‖) hs ?_ (hFint t ht) ?_ ?_ hbound_int ?_).2
    · filter_upwards [hs] with u hu
      exact (hcontF u (by
        have htu := hball u hu
        linarith [ht, htu.1])).aestronglyMeasurable
    · exact (hcontG t ht).aestronglyMeasurable
    · filter_upwards [] with x
      intro u hu
      by_cases hx : x ∈ tsupport φ
      · have hCu : ‖g u x‖ ≤ C := hC (u, x) ⟨hball u hu, hx⟩
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hCu (norm_nonneg _)
      · simp [image_eq_zero_of_notMem_tsupport hx]
    · filter_upwards [] with x
      intro u hu
      exact (hd u (by
        have huB := hball u hu
        linarith [huB.1]) x).mul_const (φ x)
  have hDeriv : HasDerivAt (fun u => pairing (f u) φ) (pairing (g t) φ) t := by
    simpa [pairing] using hDiffInt
  exact hDeriv

end
end Article
