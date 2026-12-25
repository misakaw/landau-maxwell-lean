module
public import Sharp.NoiseComparison
public import Sharp.LineSemigroup
public import Sharp.BridgeGrowth
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000



variable {p : ℝ → ℝ → ℝ → ℝ} {L K : ℝ} {d : ℕ}

/-- Independent increments in each variance parameter, with the other
parameter held fixed. The increments need not be Gaussian. -/
def IndependentIncrements (p : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ r s, 0 ≤ r → r ≤ s → ∃ P : Measure ℝ, IsProbabilityMeasure P ∧
    ∀ l, 0 ≤ l → p s l = shiftNoise P (p r l)) ∧
  (∀ l t, 0 ≤ l → l ≤ t → ∃ Q : Measure ℝ, IsProbabilityMeasure Q ∧
    ∀ r, 0 ≤ r → p r t = shiftNoise Q (p r l))

/-- Entropy comparison after a two-parameter convolution decomposition.
The input is a family of densities, without a stochastic representation. -/
theorem convolution_bridge (hp : BridgeDensities p L K) (hc : IndependentIncrements p)
    (v : Space d) :
    MonotoneOn (bridgeFunctional (noiseEntropy p) v) (Ici 0) ∧
    ∀ a, 0 ≤ a * deriv (bridgeFunctional (noiseEntropy p) v) a := by
  have h : NoiseFamily p := ⟨bridge_density hp,hc.1,hc.2⟩
  exact ⟨bridge_mono (noise_diminishing h) v (bridge_finite hp v),
    bridge_sign (noise_diminishing h) v (bridge_finite hp v)⟩


/-- The scalar direction v is arbitrary in any transverse dimension.
The densities here come from convolution with two independent semigroups. -/
theorem line_bridge {P Q : ℝ → Measure ℝ} {f : ℝ → ℝ}
    (hP : LineSemigroup P) (hQ : LineSemigroup Q)
    (hf : Measurable f) {M : ℝ} (hb : ∀ x, ‖f x‖ ≤ M)
    (hp : BridgeDensities (lineMix f P Q) L K) (v : Space d) :
    MonotoneOn (bridgeFunctional (noiseEntropy (lineMix f P Q)) v) (Ici 0) ∧
    ∀ a, 0 ≤ a * deriv (bridgeFunctional (noiseEntropy (lineMix f P Q)) v) a := by
  apply convolution_bridge hp _ v
  constructor
  · intro r s hr hs
    exact ⟨P (s-r),hP.prob _ (sub_nonneg.mpr hs),fun _ => line_first hP hQ hf hb hr hs⟩
  intro r s hr hs
  exact ⟨Q (s-r),hQ.prob _ (sub_nonneg.mpr hs),fun _ => line_second hP hQ hf hb hr hs⟩

#print axioms convolution_bridge
#print axioms line_bridge

end
end Landau.Sharp
