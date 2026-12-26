module
public import Sharp.GainVariance
public import Sharp.SpectralGain
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000

open Landau.Dynamics Landau.Velocity.Walk


theorem bridge_gain {q : ℕ} {μ : ℝ → ℝ → Measure ℝ} {c : ℝ≥0}
    (h : SpectralFamily q μ) (hc : c ≠ 0) (t : ℝ≥0) (z : Space q) :
    Real.log ((c:ℝ)+q+r2 z+t) - Real.log ((c:ℝ)+q+r2 z) ≤
    2*((∫ w, bridgeTerm (noiseEntropy (spectralDensity μ (c+t))) ((2:ℝ) • z) 1 w) -
       (∫ w, bridgeTerm (noiseEntropy (spectralDensity μ c)) ((2:ℝ) • z) 1 w)) := by
  let v : ℝ≥0 := ⟨(c:ℝ)+q+r2 z,by have := r2_nonneg z;positivity⟩
  have hv : v ≠ 0 := by
    have : 0 < (v:ℝ) := by
      change 0 < (c:ℝ)+q+r2 z
      have := r2_nonneg z
      positivity
    exact ne_of_gt (by exact_mod_cast this)
  let D := Real.log ((v:ℝ)+t) - Real.log v
  let K := (t:ℝ)/(v*((v:ℝ)+t))
  let a := bridgeTerm (noiseEntropy (spectralDensity μ c)) ((2:ℝ) • z) 1
  let b := bridgeTerm (noiseEntropy (spectralDensity μ (c+t))) ((2:ℝ) • z) 1
  have ha : Mean volume (∫ w, a w) a := ⟨bridge_finite (spectral_densities h hc) _ _,rfl⟩
  have hb : Mean volume (∫ w, b w) b :=
    ⟨bridge_finite (spectral_densities h (by positivity : c+t ≠ 0)) _ _,rfl⟩
  have hg : Mean volume 1 (gauss (d := q) 2) := mean_gauss q (by norm_num)
  have hV : Mean volume ((q:ℝ)+r2 z) (fun w =>
      gauss 2 w * spectralVariance q (r2 (w + (2:ℝ) • z)) (r2 w)) :=
    ⟨(gain_variance z).1,(gain_variance z).2⟩
  have hl := (hg.scale D).add (((hg.scale ((v:ℝ)-c)).sub hV).scale K)
  have he : D*1 + K*(((v:ℝ)-c)*1-((q:ℝ)+r2 z)) = D := by
    change D*1 + K*((((c:ℝ)+q+r2 z)-c)*1-((q:ℝ)+r2 z)) = D
    ring
  apply (hl.change_value he).le_of_le ((hb.sub ha).scale 2)
  intro w
  have hx := mul_le_mul_of_nonneg_left
    (spectral_gain h hc hv t (r2_nonneg (w+(2:ℝ) • z)) (r2_nonneg w))
    (gauss_pos w (by norm_num : (0:ℝ)<2)).le
  simp only [a,b,bridgeTerm,one_smul,D,K]
  linarith only [hx]

end
end Landau.Sharp
