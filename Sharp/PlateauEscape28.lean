module
public import Sharp.PlateauGenerator28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Plateau

variable {M : ℝ → Fin d → ℝ} {φ : Space d → ℝ} {z : Space d} {b : ℝ}

theorem flat_mean (h : LinearLaw M ν) (h₀ : ν 0 = Measure.dirac z)
    (hM : ∀ i, Continuous (fun s => M s i))
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hf : φ =ᶠ[𝓝 z] (fun _ => 0)) :
    Tendsto (fun t => pairing (ν t) φ/t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simpa only [sub_zero] using first h h₀ hM hφ hc hf

theorem flat_generator_limit (h : LinearLaw M ν) (h₀ : ν 0 = Measure.dirac z)
    (hM : ∀ i, Continuous (fun s => M s i))
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hf : φ =ᶠ[𝓝 z] (fun _ => b)) :
    Tendsto (fun t => pairing (ν t) (Landau.Velocity.backward (M t) φ)/t)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ha (i : Fin d) := smooth_D i (smooth_D i hφ)
  have he (i : Fin d) : HasCompactSupport (D i (D i φ)) :=
    (hc.fderiv_apply ℝ (e i)).fderiv_apply ℝ (e i)
  have hu (i : Fin d) :=
    ((hM i).continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.mul
      (flat_mean h h₀ hM (ha i) (he i) (flat_D (flat_D hf i) i))
  have hh := (tendsto_finsetSum Finset.univ (fun i _ => hu i)).add
    (flat_mean h h₀ hM (smooth_backward 0 hφ) (compact_backward 0 hc)
      (flat_backward h.dim hφ hf 0))
  simp only [mul_zero,Finset.sum_const_zero,add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have := h.prob t (show 0 < t from ht).le
  have hi (i : Fin d) : Integrable (fun x => M t i * D i (D i φ) x) (ν t) :=
    ((ha i).continuous.integrable_of_hasCompactSupport (he i)).const_mul _
  simp only [pairing]
  simp_rw [fun x => backward_decompose (M t) x φ]
  rw [integral_add (integrable_finsetSum _ (fun i _ => hi i))
    ((smooth_backward 0 hφ).continuous.integrable_of_hasCompactSupport (compact_backward 0 hc)),
    integral_finsetSum _ (fun i _ => hi i),add_div,Finset.sum_div]
  simp only [integral_const_mul,mul_div_assoc]

/-- A diffusion started at a point places only o(t²) mass outside an
arbitrary fixed neighborhood, as detected by any smooth compact plateau. -/
theorem second (h : LinearLaw M ν) (h₀ : ν 0 = Measure.dirac z)
    (hM : ∀ i, Continuous (fun s => M s i))
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hf : φ =ᶠ[𝓝 z] (fun _ => b)) :
    Tendsto (fun t => (pairing (ν t) φ-b)/t^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hp := (h.cont φ hφ.continuous hc).continuousWithinAt
    (show (0:ℝ) ∈ Ici 0 by exact le_rfl)
  refine HasDerivAt.lhopital_zero_nhdsGT
    (f' := fun t => pairing (ν t) (Landau.Velocity.backward (M t) φ))
    (g' := fun t => 2*t) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t hpos
    exact (tagLinear_fixedTest_deriv h hM hφ hc hpos).sub_const b
  · exact Eventually.of_forall fun t => by simpa using! (hasDerivAt_id' t).pow 2
  · filter_upwards [self_mem_nhdsWithin] with t hp
    have : 0 < t := hp
    positivity
  · have hh := (hp.mono Ioi_subset_Ici_self).tendsto.sub_const b
    simpa only [pairing,h₀,integral_dirac,hf.self_of_nhds,sub_self] using hh
  · simpa only [zero_pow (by decide : 2 ≠ 0)] using ht.pow 2
  have hh := (flat_generator_limit h h₀ hM hφ hc hf).div_const 2
  rw [zero_div] at hh
  exact hh.congr' (Eventually.of_forall fun _ => by dsimp; ring)

#print axioms flat_generator_limit
#print axioms second

end Plateau

end
end Landau.Sharp
