module

public import Landau.WeakChannels
public import Landau.DynamicsEndpoint

@[expose] public section

/-! The extended two-particle integral is the variational graph energy. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology Dynamics
open scoped RealInnerProductSpace SchwartzMap ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {d : ℕ} {ρ : Space d → ℝ} {u : Space d → ℝ}
  {μ : Measure (Space d)} {G : VectorField d} {g : VelocityL2 d} {v : Channel d → VelocityL2 d}

theorem Density.root_ae (h : Density ρ) :
    densityRootL2 ρ h.integrable h.nonneg =ᵐ[volume] sqrtDensity ρ :=
  h.sqrt_mem.coeFn_toLp

theorem Standard.cost_eq_graph (h : Standard μ) (hd : 2 ≤ d) (ha : μ ≪ volume)
    (hg : WeakGradient u G) (hw : HasWeakGraphDerivatives g v)
    (hv : ∀ c, v c =ᵐ[volume] fieldComponent G c) :
    gradientCost μ G = graphEnergy (graphWeights (diffusivity μ) (order d)) g := by
  have hp (c : Channel d) : 0 ≤ graphWeights (diffusivity μ) (order d) c := by
    exact (h.weights_pos hd ha c).le
  rw [h.cost_sum hd hg,graphEnergy_eq_of_weak _ _ _ hp hw]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hm := (memLp_congr_ae (hv c)).mp (Lp.memLp (v c))
  have hl : hm.toLp _ = v c := Lp.ext (hm.coeFn_toLp.trans (hv c).symm)
  rw [squareCost_norm hm,hl,ENNReal.ofReal_mul (hp c)]
  rfl

theorem Density.closedF_eq_graph (h : Density ρ) (hd : 2 ≤ d)
    (hs : Standard (densityMeasure ρ)) :
    closedF ρ = 4 * graphEnergy (graphWeights (diffusivity (densityMeasure ρ)) (order d))
      (densityRootL2 ρ h.integrable h.nonneg) := by
  let w := graphWeights (diffusivity (densityMeasure ρ)) (order d)
  let g := densityRootL2 ρ h.integrable h.nonneg
  have ha := density_ac ρ
  have hp (c : Channel d) : 0 < w c := hs.weights_pos hd ha c
  by_cases hi : graphEnergy w g ≠ ⊤
  · obtain ⟨v,hv⟩ := weak_of_graphEnergy_ne_top hp hi
    obtain ⟨G,hg,he⟩ := weak_components h.root_ae hv
    rw [hg.closedF_eq,hs.cost_eq_graph hd ha hg hv he]
  push Not at hi
  change closedF ρ = 4 * graphEnergy w g
  rw [hi,ENNReal.mul_top (by norm_num : (4:ℝ≥0∞) ≠ 0)]
  by_cases hex : ∃ G, WeakGradient (sqrtDensity ρ) G
  · obtain ⟨G,hg⟩ := hex
    rw [hg.closedF_eq]
    by_cases hfin : gradientCost (densityMeasure ρ) G ≠ ⊤
    · have hm := hs.component_mem hd ha hg hfin
      let v (c : Channel d) := (hm c).toLp (fieldComponent G c)
      have he (c : Channel d) : v c =ᵐ[volume] fieldComponent G c := (hm c).coeFn_toLp
      have hv := hg.hasWeak h.root_ae he
      exact (hfin ((hs.cost_eq_graph hd ha hg hv he).trans hi)).elim
    push Not at hfin
    exact (congrArg (fun a : ℝ≥0∞ => 4*a) hfin).trans (ENNReal.mul_top (by norm_num))
  exact closedF_of_no_gradient hex

theorem exists_finite_gradient (hf : closedF ρ ≠ ⊤) :
    ∃ G, WeakGradient (sqrtDensity ρ) G ∧ gradientCost (densityMeasure ρ) G ≠ ⊤ := by
  by_cases hex : ∃ G, WeakGradient (sqrtDensity ρ) G
  · obtain ⟨G,hg⟩ := hex
    exact ⟨G,hg,fun he => hf (by rw [hg.closedF_eq,he,ENNReal.mul_top (by norm_num)])⟩
  exact (hf (closedF_of_no_gradient hex)).elim

end
end Landau.Velocity
