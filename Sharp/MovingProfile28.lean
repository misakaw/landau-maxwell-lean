module
public import Sharp.MovingFrame28
public import Sharp.MovingDensity28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Moving

open Landau.Velocity.Atom

variable {j i k : Fin d} {v w : Space d}


variable {σ : Measure (Space d)} {z : Space d} {f : Space d → ℝ}

theorem identify_profile [IsFiniteMeasure μ] (hh : 0 < h) (hf : Density f)
    (he : μ.map (fromAtom σ z h) = densityMeasure f) :
    μ = densityMeasure (profile σ z h f) := by
  have := (profile_density σ z hh hf).finite
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro φ
  have hφ : Continuous (fun x => φ x) := φ.continuous
  have hF := (fromAtom_smooth σ z h).continuous
  have hT := toAtom_cont σ z h
  rw [(profile_density σ z hh hf).integral_formula,profile_pair σ z hh hf,
    ← he,pairing,integral_map hF.aemeasurable (hφ.comp hT).aestronglyMeasurable]
  simp only [Function.comp_apply,to_from σ z hh]

theorem profile_integrand (σ : Measure (Space d)) (z : Space d) (hh : 0 < h)
    (f : Space d → ℝ) :
    entropyIntegrand (profile σ z h f) = profile σ z h (adjusted σ h f) := by
  funext x
  unfold adjusted entropyIntegrand profile
  by_cases hz : f (fromAtom σ z h x) = 0
  · simp [hz]
  rw [Real.log_mul (jac_pos σ hh).ne' hz]
  ring

theorem profile_entropy (σ : Measure (Space d)) (z : Space d) (hh : 0 < h)
    (hf : Density f) (hm : (∫ x, f x) = 1)
    (hi : Integrable (entropyIntegrand f)) :
    (∫ x, entropyIntegrand (profile σ z h f) x) =
      (∫ x, entropyIntegrand f x) + Real.log (jac σ h) := by
  rw [profile_integrand σ z hh,profile_mass σ z hh]
  unfold adjusted
  rw [integral_add hi (hf.integrable.const_mul _),integral_const_mul,hm,mul_one]

theorem log_frame (hd : 2 ≤ d) (j : Fin d) (hh : 0 < h) :
    Real.log (jac (frame j) h) = ((d:ℝ)+1)/2 * Real.log h := by
  rw [frame,log_jac (Beams.standard j) hd hh,dimension,ite_eq_left (show ∃ i,
    diffusivity (Beams.pair j).start i = 0 from ⟨j,base j⟩)]

theorem rescaled_entropy [IsFiniteMeasure μ] (hd : 2 ≤ d) (hh : 0 < h)
    {u : Space d → ℝ} [IsProbabilityMeasure (law u)] (hu : Prepared u)
    (he : μ.map (fromAtom (frame j) z h) = law u) :
    H μ = H (law u) + ((d:ℝ)+1)/2 * Real.log h := by
  have hi : Integrable (entropyIntegrand (densityOf u)) := by
    change Integrable (fun x => Real.exp (u x)*Real.log (Real.exp (u x)))
    simpa only [Real.log_exp] using
      (law_integrable hu.smooth).mp (integrable_log hd hu)
  rw [H_eq (profile_density (frame j) z hh (density hu))
      (identify_profile hh (density hu) he),profile_entropy _ _ hh (density hu) (unit hu) hi,
    log_frame hd j hh,H_eq (density hu) (show law u = densityMeasure (densityOf u) from rfl)]

#print axioms rescaled_entropy

end Moving

end
end Landau.Sharp
