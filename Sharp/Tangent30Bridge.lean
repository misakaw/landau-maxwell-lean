module
public import Sharp.TangentSpectral28
public import Sharp.Brownian30Pinned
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


open scoped MeasureTheory


/-- The original tangent law and any independent standard Brownian
coordinates give the same endpoint conditional law. The same spectral
measure is used in the marginal convolution at every endpoint. -/
theorem bridge_identification {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin q → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (hi : iIndepFun (fun i w t => B i t w) P)
    (hq : 0 < q) (hc : 0 ≤ c) (j : Fin (q+1)) (v : Space (q+1)) :
    (Moving.tangent j c v).map (first j v) = Measure.pi (fun _ : Fin q => gaussianReal 0 2) ∧
    ∀ᵐ w ∂volume,
      condDistrib (last j v) (first j v) (Moving.tangent j c v) w =
        pathConditional P B (floorVar q c) (offset j v) w ∧
      pathConditional P B (floorVar q c) (offset j v) w =
        bridgeMixture P B (floorVar q c) (offset j v) w ∧
      bridgeMixture P B (floorVar q c) (offset j v) w =
        BridgeSpectrum.family q (r2 (w+(2:ℝ) • offset j v)) (r2 w) ∗
          gaussianReal 0 (floorVar q c) := by
  obtain ⟨ha,hk⟩ := conditional_spectrum hq hc j v (BridgeSpectrum.spectral q)
  have hb := brownian_conditional_density hB hi (floorVar_pos hq hc).ne'
    (BridgeSpectrum.spectral q) (offset j v)
  refine ⟨ha,?_⟩
  filter_upwards [hk,hb,BridgeSpectrum.conditional hB hi (floorVar q c) (offset j v)]
    with w h₁ h₂ h₃
  exact ⟨h₁.trans h₂.symm,h₃,BridgeSpectrum.pinned hB hi _ _ _⟩

#print axioms bridge_identification

end Tangent
end
end Landau.Sharp
