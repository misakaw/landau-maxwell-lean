module
public import Sharp.MomentLaw28Law
@[expose] public section

namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Atom MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option linter.style.haveILetI false

namespace Dual

variable {d : ℕ} [NeZero d] {μ : Measure (Space d)} {z : Space d}

/-- The actual tagged Maxwell law satisfies the complete polynomial moment
equation, with no moment assumptions on its initial probability beyond
`Standard`. -/
theorem tagLaw_polyLaw (hd : 2 ≤ d) (hμ : Standard μ) :
    Law (prescribed μ) (tagLaw μ z 1) := by
  have hlin : LinearLaw (prescribed μ) (tagLaw μ z 1) :=
    HighLaw28.tagLaw_linear hd μ z hμ
  refine ⟨?_, ?_, ?_⟩
  · intro n f hf t ht
    exact hf.tagLaw_integrable hd hμ ht
  · intro n f hf
    exact hf.tagLaw_pairing_continuous hd hμ
  · intro n f hf t ht
    let A : ℕ → ℝ → ℝ := fun N s =>
      pairing (tagLaw μ z 1 s) (fun x => cut N x*f x)
    let B : ℕ → ℝ → ℝ := fun N s =>
      pairing (tagLaw μ z 1 s)
        (Velocity.backward (prescribed μ s) (fun x => cut N x*f x))
    let F : ℝ → ℝ := fun s => pairing (tagLaw μ z 1 s) f
    let G : ℝ → ℝ := fun s =>
      pairing (tagLaw μ z 1 s) (Velocity.backward (prescribed μ s) f)
    have hcutSmooth (N : ℕ) :
        ContDiff ℝ ∞ (fun x : Space d => cut N x*f x) :=
      (smooth_cut N).mul hf.smooth
    have hcutCompact (N : ℕ) :
        HasCompactSupport (fun x : Space d => cut N x*f x) :=
      (cut_compact N).mul_right
    have hAcont (N : ℕ) : ContinuousOn (A N) (Ici (0:ℝ)) := by
      change ContinuousOn
        (fun s => pairing (tagLaw μ z 1 s) (fun x => cut N x*f x)) (Ici 0)
      exact hlin.cont _ (hcutSmooth N).continuous (hcutCompact N)
    have hEq (N : ℕ) : TimeEquation (A N) (B N) := by
      exact hlin.equation _ (hcutSmooth N) (hcutCompact N)
    have hGcont : ContinuousOn G (Ioi (0:ℝ)) :=
      (hf.tagLaw_backward_pairing_continuous hd hμ).mono Ioi_subset_Ici_self
    obtain ⟨Cpoly,hCpoly,hdom⟩ := hf.r2_mul_abs_le_exp
    have hApoint (s : ℝ) (hs : 0 ≤ s) :
        Tendsto (fun N => A N s) atTop (𝓝 (F s)) := by
      let D : ℝ := Cpoly*(Real.exp ((d:ℝ)*s)*Real.exp ((1/4:ℝ)*r2 z))
      have hscale : Tendsto (fun N : ℕ => Landau.Velocity.scale N*D)
          atTop (𝓝 0) := by
        simpa [D,mul_zero] using Landau.Velocity.scale_tendsto.mul_const D
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [hscale.eventually (Iio_mem_nhds hε)] with N hN
      have hdist : dist (A N s) (F s) ≤ Landau.Velocity.scale N*D := by
        rw [dist_comm]
        simpa [A,F,D,mul_assoc] using
          (polyPairing_cut_error (μ := μ) (z := z) hf Cpoly hCpoly hdom
            hd hμ hs N)
      exact hdist.trans_lt hN
    obtain ⟨K,hK,hKbound⟩ := hf.cut_backward_exp_bound
    have hbackInt (s : ℝ) (hs : 0 ≤ s) (N : ℕ) :
        Integrable
          (fun x => Velocity.backward (prescribed μ s) (fun y => cut N y*f y) x)
          (tagLaw μ z 1 s) := by
      let ν := tagLaw μ z 1 s
      letI : IsProbabilityMeasure ν := hlin.prob s hs
      exact (smooth_backward (prescribed μ s) (hcutSmooth N)).continuous
        |>.integrable_of_hasCompactSupport
          (compact_backward (prescribed μ s) (hcutCompact N))
    have hBpoint (s : ℝ) (hs : 0 ≤ s) :
        Tendsto (fun N => B N s) atTop (𝓝 (G s)) := by
      let ν := tagLaw μ z 1 s
      letI : IsProbabilityMeasure ν := hlin.prob s hs
      have hweight : Integrable
          (fun x : Space d => Real.exp ((1/4:ℝ)*r2 x)) ν :=
        MomentLaw28.expSquare_integrable hd hμ hs
      have hmajor : Integrable
          (fun x : Space d => K*Real.exp ((1/4:ℝ)*r2 x)) ν :=
        hweight.const_mul K
      have hpoint (N : ℕ) (x : Space d) :
          ‖Velocity.backward (prescribed μ s) (fun y => cut N y*f y) x‖ ≤
            K*Real.exp ((1/4:ℝ)*r2 x) := by
        rw [Real.norm_eq_abs]
        apply hKbound N x (prescribed μ s)
          (fun i => LinearMoments.prescribed_abs_le_two
            (ν := fun _ : ℝ => μ) hμ hd i hs)
          (hμ.prescribed_allowed hd hs)
      have hconv : ∀ᵐ x ∂ν, Tendsto
          (fun N => Velocity.backward (prescribed μ s)
            (fun y => cut N y*f y) x) atTop
          (𝓝 (Velocity.backward (prescribed μ s) f x)) :=
        ae_of_all _ fun x => backward_cut_tendsto
          hf.smooth (prescribed μ s) x
      have hlim := tendsto_integral_of_dominated_convergence
        (fun x : Space d => K*Real.exp ((1/4:ℝ)*r2 x))
        (fun N => (hbackInt s hs N).aestronglyMeasurable) hmajor
        (fun N => ae_of_all _ (hpoint N)) hconv
      simpa [B,G,pairing,ν] using hlim
    let C : ℝ := K*Real.exp ((d:ℝ)*(t+1))*Real.exp ((1/4:ℝ)*r2 z)
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hBbound (N : ℕ) (s : ℝ) (hs : s ∈ Icc (0:ℝ) (t+1)) :
        ‖B N s‖ ≤ C := by
      let ν := tagLaw μ z 1 s
      letI : IsProbabilityMeasure ν := hlin.prob s hs.1
      have hInt := hbackInt s hs.1 N
      have hweight := MomentLaw28.expSquare_integrable
        (μ := μ) (z := z) hd hμ hs.1
      have hweightBound :
          ∫ x, Real.exp ((1/4:ℝ)*r2 x) ∂ν ≤
            Real.exp ((d:ℝ)*s)*Real.exp ((1/4:ℝ)*r2 z) := by
        simpa [ν] using MomentLaw28.expSquare_integral_le hd hμ hs.1
      have htime : Real.exp ((d:ℝ)*s) ≤ Real.exp ((d:ℝ)*(t+1)) :=
        Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hs.2 (by exact_mod_cast Nat.zero_le d))
      have hprod : Real.exp ((d:ℝ)*s)*Real.exp ((1/4:ℝ)*r2 z) ≤
          Real.exp ((d:ℝ)*(t+1))*Real.exp ((1/4:ℝ)*r2 z) :=
        mul_le_mul_of_nonneg_right htime (Real.exp_pos _).le
      have hpoint (x : Space d) :
          ‖Velocity.backward (prescribed μ s) (fun y => cut N y*f y) x‖ ≤
            K*Real.exp ((1/4:ℝ)*r2 x) := by
        rw [Real.norm_eq_abs]
        apply hKbound N x (prescribed μ s)
          (fun i => LinearMoments.prescribed_abs_le_two
            (ν := fun _ : ℝ => μ) hμ hd i hs.1)
          (hμ.prescribed_allowed hd hs.1)
      change ‖∫ x, Velocity.backward (prescribed μ s)
        (fun y => cut N y*f y) x ∂ν‖ ≤ C
      calc
        _ ≤ ∫ x, ‖Velocity.backward (prescribed μ s)
            (fun y => cut N y*f y) x‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ x, K*Real.exp ((1/4:ℝ)*r2 x) ∂ν :=
          integral_mono_ae hInt.norm (hweight.const_mul K) (ae_of_all _ hpoint)
        _ = K*∫ x, Real.exp ((1/4:ℝ)*r2 x) ∂ν := by rw [integral_const_mul]
        _ ≤ K*(Real.exp ((d:ℝ)*s)*Real.exp ((1/4:ℝ)*r2 z)) :=
          mul_le_mul_of_nonneg_left hweightBound hK
        _ ≤ K*(Real.exp ((d:ℝ)*(t+1))*Real.exp ((1/4:ℝ)*r2 z)) :=
          mul_le_mul_of_nonneg_left hprod hK
        _ = C := by dsimp [C]; ring
    exact MomentLaw28.time_limit_local (b := t+1) (C := C)
      hAcont hGcont hEq hBbound hApoint hBpoint ht le_rfl

/-- Every real linear exponential moment of the actual tag law is finite at
every nonnegative time. -/
theorem tagLaw_linear_exponential_integrable (hd : 2 ≤ d) (hμ : Standard μ)
    {t a : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x : Space d => Real.exp (a*‖x‖)) (tagLaw μ z 1 t) :=
  MomentLaw28.linearExp_integrable (μ := μ) (z := z) hd hμ ht

end Dual
end
end Landau.Sharp
