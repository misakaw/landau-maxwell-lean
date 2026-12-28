module
public import Sharp.WorkDerivative28
public import Sharp.TagProduction
public import Sharp.TagHeatDerivative27
public import Sharp.ScoreSpread
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Work

variable {M : ℝ → Fin d → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

variable {R : Curve d} {β : ℝ → ℝ} {Y Z V : Ω → Space d} {W : ℝ → Ω → Space d}


theorem observed_fisher {u : Space d → ℝ} (hu : TagFields u)
    (hy : MeasurePreserving Y P (law u)) (N : Space d) :
    scoreCost P N 1 (tagScore Y u) = fisher u N (order d) := by
  rw [scoreCost,fisher_by_channels]
  refine Finset.sum_congr rfl fun c _ => ?_
  have he : scaling (d := d) 1 c = 1 := by cases c <;> rfl
  simp only [tagScore,he,one_pow,div_one,neg_sq]
  simp only [sq]
  exact congrArg (weights N (order d) c * ·)
    ((mean_pair (hu.field c) (hu.field c)).preserving hy).value

variable [IsProbabilityMeasure P]

theorem linear_work {N : ℝ → Fin d → ℝ} (hl : LinearLaw N ν)
    (hN : ∀ i, Continuous (fun t => N t i)) (ht : 0 < t)
    (hm : LawTangent P ν t Y V) {u : Space d → ℝ} (hu : TagFields u) (he : ν t = law u) :
    workPair P u Y V = -production u (N t) (order d) := by
  have hy := hm.1
  rw [he] at hy
  have hk := hu.cost hy hm.2.1 (M := N t) (fun _ hφ hc => by
    have hf := tangent_test hm ht (fun s h' => hl.second s h'.le) hφ hc
      (tagLinear_fixedTest_deriv hl hN hφ hc ht)
    rw [he] at hf
    exact hu.tag_compact hy hφ hc hf)
  rw [observed_fisher hu hy] at hk
  rw [tag_work,production,hk]
  ring

/-- The entropy-production identity holds at this very time, even if
the covariance of the visible law is smaller than the prescribed one. -/
theorem Heat.production_derivative (h : Heat M R ν β) {N : ℝ → Fin d → ℝ}
    (hl : LinearLaw N ν) (hN : ∀ i, Continuous (fun t => N t i))
    (ht : 0 < t) (hm : LawTangent P ν t Y V) :
    HasDerivAt (entropyAt ν) (-production (field R β t) (N t) (order d)) t := by
  rw [← linear_work hl hN ht hm (tagFields_of_prepared (h.prepared ht)) (h.out _ ht)]
  exact h.derivative ht hm

#print axioms Heat.production_derivative

end Work

end
end Landau.Sharp
