module
public import Sharp.TangentIdentify28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Tangent

open ProbabilityTheory Landau.Velocity.Atom
open scoped NNReal

variable {q : ℕ} {j : Fin (q+1)} {v x : Space (q+1)} {c θ : ℝ}


variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin q → ℝ≥0 → Ω → ℝ}

/-- The fixed lower variance 2q remains positive even when the axial
diffusivity divided by time tends to zero. -/
theorem output_density (hq : 0 < q) (hc : 0 ≤ c)
    (hB : ∀ i, IsBrownianReal (B i) P)
    (hi : iIndepFun (fun i w t => B i t w) P)
    (z : Space q) :
    ∃ ρ : Space q × ℝ → ℝ, Measurable ρ ∧ (∀ y, 0 < ρ y) ∧
      pathLaw P B (floorVar q c) z = volume.withDensity (fun y => ENNReal.ofReal (ρ y)) ∧
      Integrable (fun y => ρ y * Real.log (ρ y)) volume := by
  obtain ⟨μ,hμ⟩ := spectral_existence q
  have hp := (floorVar_pos hq hc).ne'
  have hm := spectral_densities hμ hp
  exact ⟨_,jointDensity_meas hm z,jointDensity_pos hm z,
    path_joint_density hB hi hp hμ z,joint_finite hm z⟩

theorem identified_nonnegative (E : Experiment (q+1)) (he : E.ContinuousPaths) (hq : 0 < q)
    (hc : 0 ≤ c) (j : Fin (q+1)) (v : Space (q+1))
    (hQ : TendstoInMeasure E.P (error E j (v j)) atTop (fun _ => (0:ℝ))) :
    (Moving.tangent j c v).map (normalize j v 1) =
      pathLaw E.P (traceB E 0 0) (floorVar q c) (offset j v) := by
  rw [terminal_normalized E he hq hc j v hQ]
  exact same_pathLaw (traceB_standard E he hq j (v j)) (traceB_indep E he j (v j))
    (traceB_standard E he hq 0 0) (traceB_indep E he 0 0)
    (floorVar_pos hq hc).ne' _

theorem increment_bound (hq : 0 < q) (hB : ∀ i, IsBrownianReal (B i) P)
    (hi : iIndepFun (fun i w t => B i t w) P) (hf : EntropyFormula P B)
    (hc : 0 < c) (hθ : θ ∈ Ioo (0:ℝ) 1)
    (j : Fin (q+1)) (v : Space (q+1)) :
    2 * Moving.increment j c θ v ≤
      Real.log ((floorVar q c:ℝ)+q+r2 (offset j v)) -
      Real.log ((floorVar q (c/θ):ℝ)+q+r2 (offset j v)) := by
  have ht := hθ.1
  have h := hf j (c/θ) (by positivity) (Moving.zoom j θ v)
  rw [zoom_axial] at h
  unfold Moving.increment
  linarith only [gain hq hB hi hc hθ j v,h,hf j c hc v]

end Tangent

end
end Landau.Sharp
