module
public import Sharp.TriPulse28Domain
public import Sharp.TriPulse28Jump
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriPulse
open Landau.Velocity.Atom Landau.Dynamics

variable {h q δ η t θ : ℝ}

open TriMoment TriMoment.Rotation
open HighLaw28 (phase angularFrequency)

variable {μ : Measure V} {T R ε : ℝ}

theorem uniform_symbol (hμ : Standard μ) (X : V) (δ η T R : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Icc 0 T, ∀ h ∈ Ico (0:ℝ) r, ∀ θ, ∀ k ∈ disk R,
      ‖expected μ X δ η t h θ k - expected μ X δ η t 0 θ k‖ ≤ ε := by
  have hc := (compact_domain T R).uniformContinuousOn_of_continuous
    (joined_cont hμ X δ η T R)
  obtain ⟨r,hr,hu⟩ := Metric.uniformContinuousOn_iff.mp hc ε hε
  refine ⟨min 1 r,lt_min zero_lt_one hr,?_⟩
  intro t ht h hh θ k hk
  obtain ⟨a,ha,hc'⟩ := principal θ
  rw [← expected_eq hc',← expected_eq hc' μ X δ η t 0]
  have h₁ : (h,t,a,k) ∈ domain T R :=
    ⟨⟨hh.1,(lt_min_iff.mp hh.2).1.le⟩,ht,ha,hk⟩
  have h₂ : ((0:ℝ),t,a,k) ∈ domain T R := ⟨⟨le_rfl,zero_le_one⟩,ht,ha,hk⟩
  have hd : dist (h,t,a,k) ((0:ℝ),t,a,k) < r := by
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,Real.dist_eq,sub_zero,abs_of_nonneg hh.1]
    exact (lt_min_iff.mp hh.2).2
  simpa only [dist_eq_norm] using! (hu _ h₁ _ h₂ hd).le

theorem expected_zero (ha : Aligned μ δ η) (X : V) (t θ : ℝ) (k : V) :
    expected μ X δ η t 0 θ k = 2 * TriLaw.generator μ X (tilt θ k) t := by
  simp only [expected,symbol_zero ha,TriLaw.generator,integral_const_mul]

theorem uniform_jump (hμ : Standard μ) (ha : Aligned μ δ η) (X : V)
    (T R : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Icc 0 T, ∀ h ∈ Ico (0:ℝ) r, ∀ θ, ∀ k ∈ disk R,
      ‖jump δ η (Real.exp (-t/2)) h θ k (fun l => TriLaw.characteristic μ X l t) -
        TriLaw.characteristic μ X (tilt θ k) t -
        (h:ℂ) * (2 * TriLaw.generator μ X (tilt θ k) t)‖ ≤ h * ε := by
  obtain ⟨r,hr,hu⟩ := uniform_symbol hμ X δ η T R hε
  refine ⟨r,hr,?_⟩
  intro t ht h hh θ k hk
  let ν := tagLaw μ X 1 t
  let : IsProbabilityMeasure ν := (HighLaw28.tagLaw_linear (by decide) μ X hμ).prob t ht.1
  change ‖jump δ η (Real.exp (-t/2)) h θ k (transform ν) - transform ν (tilt θ k) - _‖ ≤ _
  rw [jump_identity ν hh.1,← expected_zero ha X t θ k,← mul_sub,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh.1]
  exact mul_le_mul_of_nonneg_left (hu t ht h hh θ k hk) hh.1

#print axioms uniform_jump

end TriPulse
end
end Landau.Sharp
