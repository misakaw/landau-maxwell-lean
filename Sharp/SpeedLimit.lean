module
public import Sharp.PositiveInformation
public import Sharp.SmoothedSlope
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open Landau.Dynamics
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {d : ℕ} {ν : Curve d} {r s a b t : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y Z : Ω → Space d}

def travel (Y V : Ω → Space d) (h : ℝ) : Ω → Space d :=
  fun ω i => Y ω i + h * V ω i

def workPair (P : Measure Ω) (u : Space d → ℝ) (Y V : Ω → Space d) :=
  ∑ i, ∫ ω, D i u (Y ω) * V ω i ∂P

def speedSq (P : Measure Ω) (V : Ω → Space d) :=
  ∑ i, ∫ ω, (V ω i)^2 ∂P

omit [IsProbabilityMeasure P]

/-- Mean-squared convergence of velocities suffices for convergence
of the score pairing. There is no pointwise domination assumption. -/
theorem scalar_pair_limit {p v : Ω → ℝ} {w : ℝ → Ω → ℝ}
    (hp : MemLp p 2 P) (hv : MemLp v 2 P)
    (hw : ∀ᶠ h in 𝓝[≠] (0:ℝ), MemLp (w h) 2 P)
    (herr : Tendsto (fun h => ∫ ω, (w h ω-v ω)^2 ∂P) (𝓝[≠] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun h => ∫ ω, p ω*w h ω ∂P)
      (𝓝[≠] (0:ℝ)) (𝓝 (∫ ω, p ω*v ω ∂P)) := by
  have hl := herr.sqrt.const_mul (Real.sqrt (∫ ω, p ω^2 ∂P))
  rw [Real.sqrt_zero,mul_zero] at hl
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hl
  filter_upwards [hw] with h hh
  have h₁ : Integrable (fun ω => p ω * w h ω) P := hp.integrable_mul hh
  have h₂ : Integrable (fun ω => p ω * v ω) P := hp.integrable_mul hv
  rw [Real.norm_eq_abs,← integral_sub h₁ h₂]
  simp_rw [← mul_sub]
  exact integral_mul_cauchy_schwarz hp (hh.sub hv)

theorem scalar_speed_limit {v : Ω → ℝ} {w : ℝ → Ω → ℝ}
    (hv : MemLp v 2 P)
    (hw : ∀ᶠ h in 𝓝[≠] (0:ℝ), MemLp (w h) 2 P)
    (herr : Tendsto (fun h => ∫ ω, (w h ω-v ω)^2 ∂P) (𝓝[≠] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun h => ∫ ω, (w h ω)^2 ∂P)
      (𝓝[≠] (0:ℝ)) (𝓝 (∫ ω, (v ω)^2 ∂P)) := by
  have h₀ := scalar_pair_limit hv hv hw herr
  have he := (herr.add (h₀.const_mul 2)).sub_const (∫ ω, (v ω)^2 ∂P)
  rw [show (0:ℝ) + 2*(∫ ω, v ω*v ω ∂P) - (∫ ω, (v ω)^2 ∂P) = (∫ ω, (v ω)^2 ∂P)
    by simp_rw [sq]; ring] at he
  apply he.congr'
  filter_upwards [hw] with h hh
  have hu : Integrable (fun ω => (w h ω-v ω)^2) P := (hh.sub hv).integrable_sq
  have hk : Integrable (fun ω => 2*(v ω*w h ω)) P := (hv.integrable_mul hh).const_mul (2:ℝ)
  have ha : Integrable (fun ω => (w h ω-v ω)^2 + 2*(v ω*w h ω)) P := hu.add hk
  rw [← integral_const_mul, ← integral_add hu hk, ← integral_sub ha hv.integrable_sq]
  exact integral_congr_ae (ae_of_all _ fun ω => by ring)

end
end Landau.Sharp
