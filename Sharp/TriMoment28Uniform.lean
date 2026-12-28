module
public import Sharp.TriMoment28Compact
public import Sharp.TriMoment28Correct
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

namespace Scheme
variable (J : Scheme) (m : Mode)



theorem normalize_drift {t : ℝ} (ht : 0 < t) (I : List ℕ) (q h : ℝ) (w : State) :
    J.drift m I q h 1 w = t^I.length*J.normalized m I (h,(q,t⁻¹,t⁻¹ • w)) := by
  simpa only [normalized, mul_inv_cancel₀ ht.ne', smul_inv_smul₀ ht.ne'] using
    J.drift_scale m I q h t⁻¹ t (t⁻¹ • w)

theorem norm_parameters {t : ℝ} {w : State}
    (ht : 1 ≤ t) (hw : t⁻¹ • w ∈ Metric.closedBall (0:State) 1) (hq : q ∈ Icc (0:ℝ) 1) :
    (q,t⁻¹,t⁻¹ • w) ∈ compactSet := by
  have hp := zero_lt_one.trans_le ht
  exact ⟨hq,⟨by positivity,inv_le_one_of_one_le₀ ht⟩,hw⟩

theorem uniform_bound (I : List ℕ) (hi : I.length ≤ 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ Icc (0:ℝ) 1, ∀ h ∈ Icc (0:ℝ) 1,
      ∀ w : State, |J.drift m I q h 1 w| ≤ C*growth w := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod compact_parameters).exists_bound_of_continuousOn
    (J.normalized_continuous m I)
  refine ⟨|C|,abs_nonneg _,?_⟩
  intro q hq h hh w
  obtain ⟨t,ht,hm,hw⟩ := normalize w
  have hp := zero_lt_one.trans_le ht
  have he := hC (h,q,t⁻¹,t⁻¹ • w) ⟨hh,norm_parameters ht hw hq⟩
  rw [Real.norm_eq_abs] at he
  rw [J.normalize_drift m hp,abs_mul,abs_of_pos (pow_pos hp _),mul_comm |C|]
  exact mul_le_mul ((pow_le_pow_right₀ ht hi).trans hm)
    (he.trans (le_abs_self _)) (abs_nonneg _) (zero_le_one.trans (one_growth w))

variable (M : Model ι)

theorem uniform_drift (i : ι) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h in 𝓝[≥] (0:ℝ), ∀ q ∈ Icc (0:ℝ) 1, ∀ w : State,
      |J.drift M.mode (M.indices i) q h 1 w-M.table.system q (features M.indices (lift w)) i| ≤
        ε*growth w := by
  filter_upwards [compact_close compact_parameters (J.normalized_continuous M.mode (M.indices i)) he]
    with h hh q hq w
  obtain ⟨t,ht,hm,hw⟩ := normalize w
  have hp := zero_lt_one.trans_le ht
  have hu := hh _ (norm_parameters ht hw hq)
  rw [← J.correct M q w,J.normalize_drift _ hp,J.normalize_drift _ hp _ _ 0,← mul_sub,
    abs_mul,abs_of_pos (pow_pos hp _),mul_comm ε]
  exact mul_le_mul ((pow_le_pow_right₀ ht (M.length i)).trans hm) hu
    (abs_nonneg _) (zero_le_one.trans (one_growth w))

def Consistent (ε h : ℝ) : Prop :=
  ∀ q ∈ Icc (0:ℝ) 1, ∀ i : ι,
    (∀ w : State, |J.drift M.mode (M.indices i) q h 1 w -
      M.table.system q (features M.indices (lift w)) i| ≤ ε*growth w) ∧
      |increment M q h i-M.table.system q (M.table.sol q) i| ≤ ε

theorem uniform_consistency [Fintype ι] {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h in 𝓝[≥] (0:ℝ), J.Consistent M ε h := by
  have hu := Filter.eventually_all.mpr (fun i => (J.uniform_drift M i he).and (increment_close M i he))
  filter_upwards [hu] with h hh q hq i
  rw [← M.ode q]
  exact ⟨(hh i).1 q hq,(hh i).2 q hq⟩

end Scheme

#print axioms Scheme.uniform_consistency

end
end Landau.Sharp.TriMoment
