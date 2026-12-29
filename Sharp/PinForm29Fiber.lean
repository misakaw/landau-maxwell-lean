module
public import Sharp.PinForm29Identity
public import Sharp.AxialMix29Regular
public import Sharp.AxialMix29Spectrum
public import Sharp.JointFactors
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace PinForm
variable {d : ℕ}

open ProbabilityTheory
open scoped NNReal Matrix BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q : ℕ}
  {B : Fin q → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {o : Ω}
  {z u w : Space q} {a b c t : ℝ}
variable (E : Ensemble Ω q)
variable {s : ℝ≥0} {σ : ℝ → ℝ → Measure ℝ}

def slope (c : ℝ) (z w : Space q) :=
  AxialMix.score E.law (variance E c z w)

theorem fiber_eq (hs : 0 < s) (hσ : SpectralFamily q σ) (z w : Space q) :
    AxialMix.density E.law (variance E s z w) =
      fiberDensity (spectralDensity σ s) z w :=
  (valid E (show 0 < (s:ℝ) from hs) z w).spectrum E.brown E.independent hs hσ
    (identity E _ z w)

theorem slope_bound (hc : 0 < c) (z w : Space q) (x : ℝ) :
    |slope E c z w x| ≤ |x|/c :=
  (valid E hc z w).score_bound E.law x

theorem slope_congr (hs : 0 < s) {z' w' : Space q}
    (h₀ : r2 w = r2 w') (h₁ : r2 (w+(2:ℝ) • z) = r2 (w'+(2:ℝ) • z')) :
    slope E s z w = slope E s z' w' := by
  obtain ⟨σ,hσ⟩ := spectral_existence q
  refine AxialMix.score_eq (valid E (show 0 < (s:ℝ) from hs) z w) (valid E (show 0 < (s:ℝ) from hs) z' w') ?_
  rw [fiber_eq E hs hσ,fiber_eq E hs hσ,fiberDensity,fiberDensity,h₀,h₁]

theorem joint_lower (hs : 0 < s) (hσ : SpectralFamily q σ)
    (z w : Space q) (x t : ℝ) :
    Real.log (jointDensity (spectralDensity σ s) z (w,x)) +
      t*slope E s z w x - t^2/(2*(s:ℝ)) ≤
      Real.log (jointDensity (spectralDensity σ s) z (w,x+t)) := by
  have hc : 0 < (s:ℝ) := hs
  have hv := valid E hc z w
  have hp := gauss_pos w (by norm_num : (0:ℝ) < 2)
  simp only [jointDensity,← fiber_eq E hs hσ,Real.log_mul hp.ne' (hv.density_pos E.law _).ne']
  unfold slope
  linarith only [hv.lower_log E.law x t]

#print axioms fiber_eq
#print axioms slope_congr
#print axioms joint_lower

end PinForm
end
end Landau.Sharp
