module

public import Landau.WalkGrid
public import Landau.WalkConsistency

@[expose] public section

/-! A path of weak limit laws with locally bounded second moments. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000


namespace System
variable {d : ℕ} {μ : Measure (Space d)} {H C T t : ℝ} {S : System d}

def Controlled (S : System d) := ∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, S.Growth C T

variable [NeZero d] [IsProbabilityMeasure μ]

def gridLaw (S : System d) (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (H t : ℝ) (n : ℕ) : ProbabilityMeasure (Space d) :=
  ⟨S.law μ (mesh H n) (grid (mesh H n) t),S.law_prob _ _⟩

def curve (S : System d) (μ : Measure (Space d)) [IsProbabilityMeasure μ] (H : ℝ) : Curve d :=
  fun t => (limUnder refineNat (S.gridLaw μ H t) : ProbabilityMeasure (Space d))

theorem curve_prob (S : System d) (H t : ℝ) : IsProbabilityMeasure (S.curve μ H t) := by
  unfold curve
  infer_instance

theorem curve_zero (S : System d) (H : ℝ) : S.curve μ H 0 = μ := by
  have he : S.gridLaw μ H 0 = (fun _ => probOf μ) := by
    funext n
    apply ProbabilityMeasure.toMeasure_injective
    change S.law μ (mesh H n) (grid (mesh H n) 0) = μ
    simp only [grid,zero_div,Nat.floor_zero,law_zero]
  unfold curve
  rw [he,tendsto_const_nhds.limUnder_eq]
  rfl

theorem Growth.grid_moment (h : S.Growth C T) (hμ : SecondMoments μ) (hh : 0 < H)
    (ht : t ∈ Icc 0 T) :
    ∀ᶠ n in refineNat, S.gridLaw μ H t n ∈
      momentSet d (Real.exp ((1+3*C)*T) * ∫ x, weight x ∂μ) := by
  filter_upwards [(mesh_limit H).eventually_le_const zero_lt_one] with n hn
  have hp := mesh_pos hh n
  exact h.moment hp.le hn ((grid_lower hp ht.1).trans ht.2) (integrable_weight hμ)

theorem Growth.grid_limit (h : S.Growth C T) (hμ : SecondMoments μ) (hh : 0 < H)
    (ht : t ∈ Icc 0 T) :
    Tendsto (S.gridLaw μ H t) refineNat (𝓝 (limUnder refineNat (S.gridLaw μ H t))) :=
  tendsto_nhds_limUnder (exists_limit _ (h.grid_moment hμ hh ht))

theorem Growth.curve_moment (h : S.Growth C T) (hμ : SecondMoments μ) (hh : 0 < H)
    (ht : t ∈ Icc 0 T) :
    Integrable weight (S.curve μ H t) ∧ (∫ x, weight x ∂S.curve μ H t) ≤
      Real.exp ((1+3*C)*T) * ∫ x, weight x ∂μ :=
  moment_closed (h.grid_limit hμ hh ht) (h.grid_moment hμ hh ht)

theorem Controlled.second (h : S.Controlled) (hμ : SecondMoments μ) (hh : 0 < H)
    (ht : 0 ≤ t) : SecondMoments (S.curve μ H t) := by
  obtain ⟨_,hc⟩ := h t ht
  exact moments_of_weight (hc.curve_moment hμ hh ⟨ht,le_rfl⟩).1

theorem Controlled.bounded (h : S.Controlled) (hμ : SecondMoments μ) (hh : 0 < H)
    (ht : 0 ≤ T) : ∃ B : ℝ, ∀ t ∈ Icc 0 T, (∫ x, r2 x ∂S.curve μ H t) ≤ B := by
  obtain ⟨C,hc⟩ := h T ht
  refine ⟨Real.exp ((1+3*C)*T) * ∫ x, weight x ∂μ,fun t ht' => ?_⟩
  obtain ⟨hi,hb⟩ := hc.curve_moment hμ hh ht'
  exact (integral_mono (moments_of_weight hi).total.integrable hi
    (fun x => le_add_of_nonneg_left zero_le_one)).trans hb

theorem Controlled.test_limit (h : S.Controlled) (hμ : SecondMoments μ) (hh : 0 < H)
    (ht : 0 ≤ t) {φ : Space d → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun n => pairing (S.law μ (mesh H n) (grid (mesh H n) t)) φ)
      refineNat (𝓝 (pairing (S.curve μ H t) φ)) := by
  obtain ⟨_,hg⟩ := h t ht
  exact compact_pair_limit (hg.grid_limit hμ hh ⟨ht,le_rfl⟩) hφ hc

theorem Growth.end_limit (h : S.Growth C H) (hμ : SecondMoments μ) (hh : 0 < H)
    {φ : Space d → ℝ} (hφ : Continuous φ) {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) :
    Tendsto (fun n => pairing (S.law μ (mesh H n) (n+1)) φ)
      refineNat (𝓝 (pairing (S.curve μ H H) φ)) := by
  have ht : Tendsto (fun n => pairing (S.law μ (mesh H n) (grid (mesh H n) H)) φ)
      refineNat (𝓝 (pairing (S.curve μ H H) φ)) :=
    pair_limit (h.grid_limit hμ hh ⟨hh.le,le_rfl⟩) hφ hb
  simpa only [grid_end hh] using ht

end System
end
end Landau.Velocity.Walk
