module
public import Sharp.ScoreChart29Brownian
public import Sharp.ScalarRisk29Choice
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace ScoreChart
variable {d : ℕ}

open Vista (Strip spreadAt coldAt rho)
open ScalarRisk
open scoped NNReal
open Dual.SplitHeat.BeamModel (beta)
variable {q : ℕ} {k : Fin (q+1)} {T δ r S : ℝ}
private theorem integral_affine {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ) (A B C : ℝ) :
    ∫ x, (A - B*f x) + C ∂μ = A - B * ∫ x, f x ∂μ + C := by
  calc
    _ = (∫ x, A - B*f x ∂μ) + (∫ x, C ∂μ) := by
      simpa using integral_add ((integrable_const _).sub (hf.const_mul B))
        (integrable_const _)
    _ = A - B * ∫ x, f x ∂μ + C := by
      rw [integral_sub (integrable_const _) (hf.const_mul B), integral_const_mul]
      simp


theorem estimates (hq : 0 < q) (hS : 0 < S) {μ : Measure (FrameLaw.Frame k)}
    [IsProbabilityMeasure μ] (ho : FrameLaw.Axes T μ)
    (x : Space (q+1)) (hx : x k = 0) : Estimates S T μ x := by
  obtain ⟨g,hg,A,ha,hb,hi,he,hw⟩ := frame_predictor_choice hq hS ho x hx
  let ρ := Vista.rho (Dual.SplitHeat.BeamModel.beta (q+1)) T
  let R := r2 x
  let ξ := Tangent.side k x
  let u : FrameLaw.Frame k → Space q := fun O => direction O x
  have hu : ∀ O, r2 (u O) = R := by
    intro O
    simpa [u, R] using direction_norm_sq O x hx
  have hξ : r2 ξ = R := by simpa [ξ, R] using side_radius x hx
  have hfirst : ∫ O, u O ⬝ᵥ ξ ∂μ = ρ * R := by
    simpa [ρ, R, ξ, u, ScalarRisk.direction] using axes_mean_inner ho x hx
  have hc1 : Continuous (fun O : FrameLaw.Frame k => u O ⬝ᵥ ξ) := by
    dsimp [u, ScalarRisk.direction]
    have hm := FrameLaw.continuous_matrix k
    unfold dotProduct
    fun_prop
  have hi1 : Integrable (fun O : FrameLaw.Frame k => u O ⬝ᵥ ξ) μ :=
    hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiff : ∫ O, r2 (u O - ρ • ξ) ∂μ = R * (1-ρ^2) := by
    have hpoint : ∀ O, r2 (u O - ρ • ξ) = R - 2*ρ*(u O ⬝ᵥ ξ) + ρ^2*R := by
      intro O
      have hu' : u O ⬝ᵥ u O = R := by simpa [r2, dotProduct, pow_two] using hu O
      have hξ' : ξ ⬝ᵥ ξ = R := by simpa [r2, dotProduct, pow_two] using hξ
      have hr2 : ∀ v : Space q, r2 v = v ⬝ᵥ v := by
        intro v
        simp [r2, dotProduct, pow_two]
      calc
        r2 (u O - ρ • ξ) = (u O - ρ • ξ) ⬝ᵥ (u O - ρ • ξ) := hr2 _
        _ = u O ⬝ᵥ u O - ρ*(ξ ⬝ᵥ u O) - ρ*(u O ⬝ᵥ ξ) + ρ^2*(ξ ⬝ᵥ ξ) := by
          simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
            smul_eq_mul]
          ring
        _ = R - 2*ρ*(u O ⬝ᵥ ξ) + ρ^2*R := by rw [hu', hξ', dotProduct_comm ξ (u O)]; ring
    calc
      _ = ∫ O, R - 2*ρ*(u O ⬝ᵥ ξ) + ρ^2*R ∂μ := by
        apply integral_congr_ae
        filter_upwards with O
        exact hpoint O
      _ = R - 2*ρ * ∫ O, u O ⬝ᵥ ξ ∂μ + ρ^2*R := integral_affine hi1 R (2*ρ) (ρ^2*R)
      _ = R * (1-ρ^2) := by rw [hfirst]; ring
  have hcontdiff : Continuous (fun O : FrameLaw.Frame k => r2 (u O - ρ • ξ)) := by
    dsimp [u, ScalarRisk.direction, r2]
    have hm := FrameLaw.continuous_matrix k
    fun_prop
  have hj := hcontdiff.integrable_of_hasCompactSupport
    (μ:=μ) (HasCompactSupport.of_compactSpace _)
  have hn : noiseMeasure q = gaussian q := by
    have htwo : (2:ℝ).toNNReal = (2:ℝ≥0) := by ext; norm_num
    rw [noiseMeasure,htwo]
    rfl
  rw [hn] at hw hi he
  exact ⟨g,hg.measurable,hw,hi,hj,he.trans ha,he.trans hb,hdiff.le⟩

/-- Endpoint estimate for the original Brownian observable, uniform
in the initial velocity. The predictor is chosen using the two exact
finite-dimensional risks. -/
theorem limit_strip (hu : Strip (q+1) T δ r) (k : Fin (q+1)) (x : Space (q+1)) :
    Beryl.Limit k x T δ := by
  have hd := hu.dim
  apply brownian hu
  intro μ hμ ho
  exact estimates (by omega) (zero_lt_one.trans_le (Vista.spread_one hd δ T k x))
    ho _ (ShadowLaw.cold_zero δ T k x)

#print axioms limit_strip

end ScoreChart
end
end Landau.Sharp
