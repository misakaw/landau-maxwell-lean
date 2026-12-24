module

public import Landau.MeasureCoordinates
public import Landau.EntropyContinuity
public import Landau.MonotoneDensity

@[expose] public section

/-! Entropy and production at positive times in a general orthogonal frame.
We select the Radon--Nikodym density on each time slice. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {d : ℕ} {μ : Measure (Space d)} {ν ξ : Curve d} {t : ℝ}

def entropyAt (ν : Curve d) (t : ℝ) := ∫ x, entropyIntegrand (canonicalDensity (ν t)) x
def dissipationAt (ν : Curve d) (t : ℝ) := (closedD (canonicalDensity (ν t))).toReal

variable {P : Similarity d} {ρ : Space d → ℝ}

theorem Similarity.entropy_ae (hp : P.factor = 1) (hf : Density ρ)
    (he : ν t = densityMeasure ρ) :
    entropyIntegrand (canonicalDensity (P.path 1 ν t)) =ᵐ[volume]
      (fun x => entropyIntegrand ρ (P.symm.act x)) := by
  rw [path,one_mul]
  filter_upwards [P.canonical_map zero_lt_one hf he] with x hx
  simp only [entropyIntegrand,hx,density,unit_jac hp,one_mul]

theorem Similarity.entropy_eq (hp : P.factor = 1) (hf : Density (canonicalDensity (ν t)))
    (he : ν t = densityMeasure (canonicalDensity (ν t))) :
    entropyAt (P.path 1 ν) t = entropyAt ν t := by
  rw [entropyAt,entropyAt,integral_congr_ae (Similarity.entropy_ae hp hf he),
    P.symm.integral_comp,P.jac_symm,unit_jac hp,inv_one,one_mul]

theorem Weak.frame_at (h : Weak ν) (hS : StaticEstimate d) (h₀ : Normalized (ν 0))
    (hp : P.factor = 1) (ht : 0 < t) :
    entropyAt (P.path 1 ν) t = entropyAt ν t ∧ dissipationAt (P.path 1 ν) t = dissipationAt ν t := by
  obtain ⟨hf,he,_⟩ := h.regular_normalized hS h₀ ht
  exact ⟨Similarity.entropy_eq hp hf he,congrArg ENNReal.toReal (P.canonical_D hf he)⟩

theorem Weak.loss_in_original_frame (h : Weak ν) (hS : StaticEstimate d) (h₀ : Normalized (ν 0))
    (hp : P.factor = 1)
    (hi : Dynamics.IntegratedLoss (entropyAt (P.path 1 ν)) (dissipationAt (P.path 1 ν))) :
    Dynamics.IntegratedLoss (entropyAt ν) (dissipationAt ν) := by
  intro s t hs hst
  rw [← (h.frame_at hS h₀ hp hs).1,← (h.frame_at hS h₀ hp (hs.trans hst)).1,hi hs hst]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  exact (h.frame_at hS h₀ hp (hs.trans_le hu.1)).2

theorem Weak.production_antitone (h : Weak ν) (hS : StaticEstimate d) (h₀ : Normalized (ν 0)) :
    AntitoneOn (dissipationAt ν) (Ioi 0) := by
  intro s hs t _ hst
  apply ENNReal.toReal_mono (h.regular_normalized hS h₀ hs).2.2.2
  refine (h.positive_decay hS h₀ hs hst).2.trans ?_
  apply mul_le_of_le_one_left'
  rw [ENNReal.ofReal_le_one,Real.exp_le_one_iff]
  linarith

end
end Landau.Velocity
