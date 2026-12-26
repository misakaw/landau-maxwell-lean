module
public import Sharp.SineProduct
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped NNReal
open ProbabilityTheory

open Landau.Velocity.Walk Landau.Dynamics

def SineLaw (q : ℕ) (c : ℝ≥0) (r l : ℝ) (P : Measure ℝ) : Prop :=
  IsProbabilityMeasure P ∧ ∀ ξ : ℝ, charFun P ξ =
    Complex.exp (-(c:ℂ)*ξ^2/2) * ∏' n, sineFactor q r l ξ n

def lawEntropy (P : Measure ℝ) : ℝ :=
  lineEntropy (fun x => (P.rnDeriv volume x).toReal)

variable {q : ℕ} {c : ℝ≥0} {r l : ℝ} {μ : ℝ → ℝ → Measure ℝ}

theorem spectral_unique (h : SpectralFamily q μ) (hc : c ≠ 0)
    (hr : 0 ≤ r) (hl : 0 ≤ l) :
    ∀ P : Measure ℝ, SineLaw q c r l P ↔ P = lineLaw (spectralDensity μ c r l) := by
  have := h.prob r l
  have hp : IsProbabilityMeasure (lineLaw (spectralDensity μ c r l)) := by
    unfold spectralDensity smoothedLine
    rw [gaussian_conv hc]
    infer_instance
  intro P
  constructor
  · rintro ⟨hP, h'⟩
    exact Measure.ext_of_charFun (funext fun ξ =>
      (h' ξ).trans (spectral_product h hc hr hl ξ).symm)
  · rintro rfl
    exact ⟨hp, spectral_product h hc hr hl⟩

theorem law_entropy_density {p : ℝ → ℝ} (hp : EntropyDensity p) :
    lawEntropy (lineLaw p) = lineEntropy p := by
  have h := Measure.rnDeriv_withDensity volume
    (ENNReal.measurable_ofReal.comp hp.measurable)
  unfold lawEntropy lineEntropy
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with x hx
  have he : (Measure.rnDeriv (lineLaw p) volume x).toReal = p x :=
    (congrArg ENNReal.toReal hx).trans (ENNReal.toReal_ofReal (hp.positive x).le)
  simp only [lineEnergy, he]

/-- The supplied laws can depend on the full starting point and endpoint.
Only their characteristic functions enter the identification. -/
def endpointEntropy (P : Space q → Space q → Measure ℝ) (v : Space q) (a : ℝ) :=
  ∫ w, gauss 2 w * lawEntropy (P (a • v) w)

theorem endpoint_formula (h : SpectralFamily q μ) (hc : c ≠ 0)
    {L K : ℝ} (hb : BridgeDensities (spectralDensity μ c) L K)
    {P : Space q → Space q → Measure ℝ}
    (hp : ∀ z w, SineLaw q c (r2 (w + (2:ℝ) • z)) (r2 w) (P z w))
    (v : Space q) :
    endpointEntropy P v = bridgeFunctional (noiseEntropy (spectralDensity μ c)) ((2:ℝ) • v) := by
  funext a
  apply integral_congr_ae
  filter_upwards with w
  unfold bridgeTerm noiseEntropy
  rw [(spectral_unique h hc (r2_nonneg _) (r2_nonneg _) _).mp (hp (a • v) w),
    law_entropy_density (bridge_density hb _ _ (r2_nonneg _) (r2_nonneg _)), smul_comm a (2:ℝ)]


end
end Landau.Sharp
