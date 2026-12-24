module

public import Landau.MatrixFlow

@[expose] public section

/-! Positive-time density formation in the original coordinates and
coordinate-invariant entropy production at unit mass. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {d : ℕ} {μ : Measure (Space d)} {ν ξ : Curve d} {t : ℝ}

open Dynamics
variable {P : Similarity d} {k s : ℝ} {ρ : Space d → ℝ}

theorem Similarity.recover_density (hk : 0 < k) (hf : Density ρ)
    (he : P.image k μ = densityMeasure ρ) :
    Density (canonicalDensity μ) ∧ μ = densityMeasure (canonicalDensity μ) := by
  refine (P.symm.density_valid (inv_pos.mpr hk) hf).canonical_of_eq ?_
  rw [P.symm.density_image (inv_pos.mpr hk),← he,P.image_symm hk]

theorem Weak.recovered (h : Weak ν) (hS : StaticEstimate d) (ht : 0 < t)
    (hk : 0 < k) (hs : Standard (P.image k (ν 0))) :
    Density (canonicalDensity (ν t)) ∧ ν t = densityMeasure (canonicalDensity (ν t)) := by
  have hw := P.standard_path hk h hs
  obtain ⟨hf,he⟩ := hw.canonical hS (mul_pos (inv_pos.mpr hk) ht)
  rw [Similarity.path,mul_inv_cancel_left₀ hk.ne'] at he hf
  exact Similarity.recover_density hk hf he

theorem Weak.regular_measure (h : Weak ν) (hS : StaticEstimate d) (ht : 0 < t)
    (hm : 0 < mass (ν 0))
    (hs : 0 < Principal.spread (ν 0) (Principal.center (ν 0))) :
    Density (canonicalDensity (ν t)) ∧ ν t = densityMeasure (canonicalDensity (ν t)) := by
  have _ := h.finite 0 le_rfl
  obtain ⟨P,hP⟩ := Principal.normalization h.dim (h.second 0 le_rfl) hm hs
  exact h.recovered hS ht (inv_pos.mpr hm) hP

theorem Similarity.canonical_map (P : Similarity d) (hk : 0 < k)
    (hf : Density ρ) (he : μ = densityMeasure ρ) :
    canonicalDensity (P.image k μ) =ᵐ[volume] P.density k ρ :=
  (P.density_valid hk hf).canonical_ae (by rw [he,P.density_image hk])

theorem Similarity.canonical_D (P : Similarity d) (hf : Density ρ)
    (he : ν t = densityMeasure ρ) :
    closedD (canonicalDensity (P.path 1 ν t)) = closedD ρ := by
  rw [path,one_mul,closedD_congr (P.canonical_map zero_lt_one hf he),
    P.closedD_image zero_lt_one hf,ENNReal.ofReal_one,one_pow,one_mul]

theorem Weak.regular_normalized (h : Weak ν) (hS : StaticEstimate d)
    (h₀ : Normalized (ν 0)) (ht : 0 < t) :
    Density (canonicalDensity (ν t)) ∧ ν t = densityMeasure (canonicalDensity (ν t)) ∧
    closedD (canonicalDensity (ν t)) ≤ ENNReal.ofReal (128*d / (Real.exp (2*t)-1)) ∧
    closedD (canonicalDensity (ν t)) ≠ ⊤ := by
  obtain ⟨P,_,_,hP⟩ := h₀.axes
  obtain ⟨hf,he⟩ := h.recovered hS ht zero_lt_one hP
  refine ⟨hf,he,?_⟩
  rw [← P.canonical_D hf he]
  exact ((P.standard_path zero_lt_one h hP).regular hS ht).2.2

theorem Weak.positive_decay (h : Weak ν) (hS : StaticEstimate d)
    (h₀ : Normalized (ν 0)) (hs : 0 < s) (hst : s ≤ t) :
    closedD (canonicalDensity (ν t)) ≤
      extendedDecayProfile (128*d) (t-s) (closedD (canonicalDensity (ν s))) ∧
    closedD (canonicalDensity (ν t)) ≤
      ENNReal.ofReal (Real.exp (-2*(t-s))) * closedD (canonicalDensity (ν s)) := by
  obtain ⟨P,_,_,hP⟩ := h₀.axes
  have hh := P.standard_path zero_lt_one h hP
  obtain ⟨hf,he⟩ := h.recovered hS hs zero_lt_one hP
  obtain ⟨hg,hg'⟩ := h.recovered hS (hs.trans_le hst) zero_lt_one hP
  rw [← P.canonical_D hf he,← P.canonical_D hg hg']
  exact ⟨hh.canonical_decay hS hs hst,hh.canonical_exponential hS hs hst⟩

end
end Landau.Velocity
