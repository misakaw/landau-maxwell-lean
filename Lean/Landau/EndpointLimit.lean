module

public import Landau.DynamicsSmoothing
public import Landau.GaussianLimit
public import Landau.NormalizedEndpoints

@[expose] public section

/-!
# Convergence of the actual regularizations at any normalized density

All spatial approximation and recovery statements are discharged here.
Even at infinite production there is convergence in the extended reals.
-/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology Dynamics
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {d : ℕ} {μ : Measure (Space d)} {ρ : Space d → ℝ}
  {r s a b : ℝ} {ν : Curve d}

theorem Standard.prepared_mix (hn : Standard μ) (r : ℝ) (hs : 0 < s) :
    Prepared (logMix μ r s) := by
  let _ := hn.prob
  let ν : Curve d := fun _ => μ
  have hu := smooth_logMix μ r hs
  have ht : (0:ℝ) ≤ 0 := le_rfl
  exact ⟨hu,(hn.mixed_moments r hs).velocity,
    fun i => (Envelope.score ν r i hs).enlarge.square_mem ht hn hs (smooth_D i hu).continuous,
    fun i j => (Envelope.hessian ν r i j hs).enlarge.square_mem ht hn hs
      (smooth_D i (smooth_D j hu)).continuous,
    fun i j => (Envelope.rotation ν r i j hs).square_mem ht hn hs (smooth_rot i j hu).continuous,
    fun i j k => (Envelope.mixed ν r i j k hs).square_mem ht hn hs
      (smooth_D k (smooth_rot i j hu)).continuous⟩

theorem Standard.mixD_nonneg (hn : Standard μ) (hd : 2 ≤ d) (hrs : Rescaling r s) :
    0 ≤ smoothedProduction μ r s := by
  let _ := hn.prob
  let _ := prob_logMix μ r hrs.2.1
  rw [smoothedProduction,← hn.mixed_diffusion r hd hrs]
  exact (hn.prepared_mix r hrs.2.1).production_nonneg hd (hn.mixed_trace r hrs)

theorem Density.bounds (h : Density ρ) (hs : Standard (densityMeasure ρ)) :
    BoundsAt ρ := fun G hg hm n =>
  weak_channel_bounds h hs G hg hm (rescaling_reg n).1 (rescaling_reg n).2.1

theorem Density.closedF_limit (h : Density ρ) (hs : Standard (densityMeasure ρ)) (hd : 2 ≤ d) :
    Tendsto (fun n => closedF (regDensity ρ n)) atTop (𝓝 (closedF ρ)) :=
  closedF_reg_tendsto h hd hs (h.root_limit hs)
    (fun n => hs.prepared_mix _ (rescaling_reg n).2.1) (h.bounds hs)

theorem Density.closedD_limit (h : Density ρ) (hs : Standard (densityMeasure ρ)) (hd : 2 ≤ d) :
    Tendsto (fun n => closedD (regDensity ρ n)) atTop (𝓝 (closedD ρ)) :=
  closedD_reg_tendsto hs (h.closedF_limit hs hd)

theorem Density.regProd_limit (h : Density ρ) (hs : Standard (densityMeasure ρ))
    (hd : 2 ≤ d) (hf : closedD ρ ≠ ⊤) : Tendsto (regProd ρ) atTop (𝓝 (closedD ρ).toReal) :=
  regProd_tendsto h hd hs (h.root_limit hs) (h.bounds hs)
    (fun n => hs.prepared_mix _ (rescaling_reg n).2.1)
    (fun n => hs.mixD_nonneg hd (rescaling_reg n)) hf

theorem MomentFlow.decay (h : MomentFlow ν) (hS : StaticEstimate d)
    (ha : 0 ≤ a) (hab : a < b)
    {f g : Space d → ℝ} (hf : Density f) (hg : Density g)
    (he : ν a = densityMeasure f) (he' : ν b = densityMeasure g) :
    closedD g ≤ extendedDecayProfile (128*(d:ℝ)) (b-a) (closedD f) :=
  h.endpoint_decay hS ha hab hf hg he he'
    (fun _ hρ hs => hρ.root_limit hs) (fun _ hρ hs => hρ.bounds hs)

theorem MomentFlow.high_endpoints (h : MomentFlow ν) (hd : 3 ≤ d)
    (ha : 0 ≤ a) (hab : a < b)
    {f g : Space d → ℝ} (hf : Density f) (hg : Density g)
    (he : ν a = densityMeasure f) (he' : ν b = densityMeasure g) :
    closedD g ≤ extendedDecayProfile (128*(d:ℝ)) (b-a) (closedD f) :=
  h.decay (high_static_estimate hd) ha hab hf hg he he'

end
end Landau.Velocity
