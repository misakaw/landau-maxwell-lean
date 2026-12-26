module
public import Sharp.AdvanceCovariance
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

def varianceTerm (ν : Curve d) (t : ℝ) : ℝ :=
  ∑ i, (varianceRate ν t i/2) / diagonal (ν t) i

def residualCost (P : Measure Ω) (μ : Measure (Space d)) (Y V : Ω → Space d)
    (A : Fin d → ℝ) (b : ℝ) :=
  ∑ i, Real.sqrt (1/b - 1/diagonal μ i) *
      Real.sqrt (∫ ω, (V ω i - A i*Y ω i)^2 ∂P)

/-- Purely quadratic transport test on a sequence of forward times.
The marginal laws are the actual laws with no Gaussian regularization. -/
def ResidualSteps (P : Measure Ω) (ν : Curve d) (Y : Ω → Space d) (t B R : ℝ) : Prop :=
  MeasurePreserving Y P (ν t) ∧
    ∀ ε : ℝ, 0 < ε → ∃ᶠ h in 𝓝[>] (0:ℝ),
      ∃ (V : Ω → Space d) (A : Fin d → ℝ) (δ : ℝ),
        MeasurePreserving (travel Y V h) P (ν (t+h)) ∧ speedSq P V ≤ B ∧
        MinDiffusion (ν 0) δ ∧ residualCost P (ν t) Y V A (bandClock d δ t) ≤ R+ε

theorem residual_step_bound (hv : MomentFlow ν) (ht : 0 < t) {B R : ℝ}
    (hs : ResidualSteps P ν Y t B R) :
    dissipationAt ν t ≤ varianceTerm ν t + R := by
  let F (h : ℝ) := ∑ i, (((diagonal (ν (t+h)) i - diagonal (ν t) i)/h)/2) /
      diagonal (ν t) i
  have hl : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 (varianceTerm ν t)) :=
    tendsto_finsetSum Finset.univ fun i _ =>
      ((variance_slope hv ht i).div_const 2).div_const _
  by_contra! hn
  obtain ⟨K,hK,hD⟩ := exists_between hn
  obtain ⟨ε,hε,hε'⟩ : ∃ ε : ℝ, 0 < ε ∧ varianceTerm ν t + ε + (R+ε) < K :=
    ⟨(K-(varianceTerm ν t+R))/3, by linarith, by linarith⟩
  have hlim := hl.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
  have hu := forced_displacement hv ht hs.1 B hD
  obtain ⟨h,⟨V,A,δ,hz,hb,hm,hcost⟩,h₀,h₁,h₂⟩ :=
    ((hs.2 ε hε).and_eventually (hu.and (hlim.and self_mem_nhdsWithin))).exists
  have hp : 0 < h := h₂
  have ha : displacementCost P (ν t) Y V A (bandClock d δ t) ≤
      F h + residualCost P (ν t) Y V A (bandClock d δ t) := by
    rw [displacementCost,Finset.sum_add_distrib]
    refine add_le_add ?_ le_rfl
    exact Finset.sum_le_sum fun i _ =>
      div_le_div_of_nonneg_right (advance_covariance hv ht hs.1 hp hz i)
        ((hv.normal t ht.le).diag_nonneg i)
  have h₃ := (h₀ V hz hb A δ hm).trans_le ha
  linarith only [h₃,h₁,hcost,hε']

end
end Landau.Sharp
