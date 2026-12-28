module
public import Sharp.Arc28Compact
public import Sharp.Arc28DriftAll
public import Sharp.Arc28EquationAll
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


theorem normalize_drift {t : ℝ} (ht : 0 < t) (I : List Coord) (q h : ℝ) (w : State) :
    drift I q h 1 w = t^I.length*normalized I (h,(q,t⁻¹,t⁻¹ • w)) := by
  simpa only [normalized, mul_inv_cancel₀ ht.ne', smul_inv_smul₀ ht.ne'] using
    drift_scale I q h t⁻¹ t (t⁻¹ • w)

theorem norm_parameters {t : ℝ} {w : State}
    (ht : 1 ≤ t) (hw : t⁻¹ • w ∈ Metric.closedBall (0:State) 1) (hq : q ∈ Icc (0:ℝ) 1) :
    (q,t⁻¹,t⁻¹ • w) ∈ compactSet := by
  have hp := zero_lt_one.trans_le ht
  exact ⟨hq,⟨by positivity,inv_le_one_of_one_le₀ ht⟩,hw⟩

theorem uniform_bound (I : List Coord) (hi : I.length ≤ 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ Icc (0:ℝ) 1, ∀ h ∈ Icc (0:ℝ) 1,
      ∀ w : State, |drift I q h 1 w| ≤ C*growth w := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod compact_parameters).exists_bound_of_continuousOn
    (normalized_continuous I)
  refine ⟨|C|,abs_nonneg _,?_⟩
  intro q hq h hh w
  obtain ⟨t,ht,hm,hw⟩ := normalize w
  have hp := zero_lt_one.trans_le ht
  have he := hC (h,q,t⁻¹,t⁻¹ • w) ⟨hh,norm_parameters ht hw hq⟩
  rw [Real.norm_eq_abs] at he
  rw [normalize_drift hp,abs_mul,abs_of_pos (pow_pos hp _),mul_comm |C|]
  exact mul_le_mul ((pow_le_pow_right₀ ht hi).trans hm)
    (he.trans (le_abs_self _)) (abs_nonneg _) (zero_le_one.trans (one_growth w))

theorem uniform_drift (i : Key) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h in 𝓝[≥] (0:ℝ), ∀ q ∈ Icc (0:ℝ) 1, ∀ w : State,
      |drift (indices i) q h 1 w-system q (features w) i| ≤ ε*growth w := by
  filter_upwards [compact_close compact_parameters (normalized_continuous (indices i)) he]
    with h hh q hq w
  obtain ⟨t,ht,hm,hw⟩ := normalize w
  have hp := zero_lt_one.trans_le ht
  have hu := hh _ (norm_parameters ht hw hq)
  rw [← correct q w,normalize_drift hp, normalize_drift hp _ _ 0,← mul_sub,
    abs_mul, abs_of_pos (pow_pos hp _),mul_comm ε]
  exact mul_le_mul ((pow_le_pow_right₀ ht (degree i)).trans hm) hu
    (abs_nonneg _) (zero_le_one.trans (one_growth w))

theorem uniform_consistency {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h in 𝓝[≥] (0:ℝ), ∀ q ∈ Icc (0:ℝ) 1, ∀ i : Key,
      (∀ w : State, |drift (indices i) q h 1 w-system q (features w) i| ≤ ε*growth w) ∧
      |increment q h i-system q (solution q) i| ≤ ε := by
  have hu := Filter.eventually_all.mpr (fun i => (uniform_drift i he).and (increment_close i he))
  filter_upwards [hu] with h hh q hq i
  rw [← equations q]
  exact ⟨(hh i).1 q hq,(hh i).2 q hq⟩

#print axioms uniform_consistency

end Arc

end
end Landau.Sharp
