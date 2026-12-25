module
public import Sharp.MixMoment
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000



variable {μ : ℝ → ℝ → Measure ℝ} {ψ φ : ℝ → ℂ} {f : ℝ → ℝ} {K L : ℝ}

def shiftControl (f : ℝ → ℝ) (K : ℝ) := 2*(∫ z, z^2*f z) + 2*K

theorem smoothed_densities (hμ : FourierSplitting μ ψ φ)
    (hf : SmoothNoise f L) (hk : 0 ≤ K)
    (hm : ∀ r l, 0 ≤ r → 0 ≤ l → Integrable (fun x => x^2) (μ r l) ∧
      (∫ x, x^2 ∂μ r l) ≤ K*(1+r+l))
    (hj : Measurable (fun z : (ℝ × ℝ) × ℝ => smoothedLine μ f z.1.1 z.1.2 z.2)) :
    BridgeDensities (smoothedLine μ f) L (shiftControl f K) := by
  have hi : 0 ≤ ∫ x, x^2*f x := integral_nonneg fun x =>
    mul_nonneg (sq_nonneg x) (hf.range x).1.le
  refine ⟨hj,?_,?_,?_,?_,?_,by unfold shiftControl; positivity⟩
  · intro r l hr hl z
    have := hμ.prob r l hr hl
    exact cell_range (μ r l) (fun x => f (z-x))
      (hf.measurable.comp (measurable_const.sub measurable_id))
      (fun _ => (hf.range _).1) (fun _ => (hf.range _).2)
  · intro r l hr hl
    have := hμ.prob r l hr hl
    exact (shift_average (μ r l) f hf.measurable hf.integrable).1
  · intro r l hr hl
    have := hμ.prob r l hr hl
    exact (shift_average (μ r l) f hf.measurable hf.integrable).2.trans hf.one
  · intro r l hr hl
    have := hμ.prob r l hr hl
    exact (shifted_second hf (hm r l hr hl).1).1
  intro r l hr hl
  have := hμ.prob r l hr hl
  refine (shifted_second hf (hm r l hr hl).1).2.trans ?_
  unfold shiftControl
  linarith only [(hm r l hr hl).2,mul_nonneg hi hr,mul_nonneg hi hl]

/-- A Fourier test for the limiting entropy sign. This theorem takes
scalar probability measures, without postulating an entropy inequality. -/
theorem fourier_bridge {d : ℕ} (hμ : FourierSplitting μ ψ φ)
    (hf : SmoothNoise f L) (hk : 0 ≤ K)
    (hm : ∀ r l, 0 ≤ r → 0 ≤ l → Integrable (fun x => x^2) (μ r l) ∧
      (∫ x, x^2 ∂μ r l) ≤ K*(1+r+l))
    (hj : Measurable (fun z : (ℝ × ℝ) × ℝ => smoothedLine μ f z.1.1 z.1.2 z.2))
    (v : Space d) :
    let H := bridgeFunctional (noiseEntropy (smoothedLine μ f)) v
    MonotoneOn H (Ici 0) ∧ ∀ a b, HasDerivAt H b a → 0 ≤ a*b := by
  have hb : ∀ x, ‖f x‖ ≤ L := by
    intro x
    rw [Real.norm_eq_abs,abs_of_pos (hf.range x).1]
    exact (hf.range x).2
  have h := convolution_bridge (smoothed_densities hμ hf hk hm hj)
    (fourier_increments hμ hf.measurable hb) v
  refine ⟨h.1,?_⟩
  intro a b h'
  rw [← h'.deriv]
  exact h.2 a

#print axioms smoothed_densities
#print axioms fourier_bridge

end
end Landau.Sharp
