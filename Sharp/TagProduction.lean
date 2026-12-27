module
public import Sharp.TagLimits
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


open Landau.Velocity.Atom

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y V : Ω → Space d} {u : Space d → ℝ} {M : Space d}

omit [IsProbabilityMeasure P] in
theorem tag_self (P : Measure Ω) (Y : Ω → Space d) (M : Space d)
    (u : Space d → ℝ) :
    tagPairing P Y M (tagScore Y u) u = -scoreCost P M 1 (tagScore Y u) := by
  rw [tagPairing,scoreCost,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have he : scaling (d := d) 1 c = 1 := by cases c <;> rfl
  simp only [tagScore,he,one_pow,div_one,neg_sq,mul_neg,← pow_two,integral_neg]

omit [IsProbabilityMeasure P] in
theorem tag_work (P : Measure Ω) (Y V : Ω → Space d) (u : Space d → ℝ) :
    workPair P u Y V = -tangentPair P (tagScore Y u) V := by
  rw [workPair,tangentPair,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [tagScore,neg_mul,integral_neg,neg_neg]
    rfl

theorem TagFields.unit (hu : TagFields u) (hy : MeasurePreserving Y P (law u)) :
    tangentPair P (tagScore Y u) Y = (d:ℝ) := by
  unfold tangentPair
  have he (i : Fin d) : (∫ p, tagScore Y u (.inl i) p * Y p i ∂P) = 1 :=
    ((hu.coordinate hy i).congr (g := fun p => tagScore Y u (.inl i) p * Y p i)
      (fun _ => mul_comm _ _)).value
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

theorem TagFields.cost (hu : TagFields u) (hy : MeasurePreserving Y P (law u))
    (hv : ∀ i, MemLp (fun p => V p i) 2 P)
    (h : ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      TagTest P Y V M (tagScore Y u) φ) :
    scoreCost P M 1 (tagScore Y u) = (d:ℝ) + tangentPair P (tagScore Y u) V := by
  have he := hu.log_test hy hv h
  rw [TagTest,tag_self,tag_work,tag_work,hu.unit hy] at he
  linarith only [he]

variable {ι : Type*} [Fintype ι] [NeZero d] {E : Experiment d} {A : Cloud ι d}

/-- Entropy production of a single kernel. The scores are evaluated on the
actual common realization and the coefficients come from the full input law. -/
theorem ClockDerivative.tag_cost {W : World d → Space d}
    (h : ClockDerivative E A.start t W) (hv : MomentFlow ν)
    (he : ν 0 = A.start) (ht : 0 < t) (k : ι)
    (hu : TagFields u) (hk : tagFlow A k t = law u) :
    scoreCost (A.atAtom E k) (prescribed A.start t) 1
      (tagScore (clockPosition E A.start t) u) = (d:ℝ) +
    tangentPair (A.atAtom E k) (tagScore (clockPosition E A.start t) u) W := by
  have := clock_atAtom_prob E A k
  have hm := h.tagged hv he ht k
  have hy := hm.1
  rw [hk] at hy
  exact hu.cost hy hm.2.1 fun _ hφ hc => h.tag_test hv he ht k hu hk hφ hc

#print axioms TagFields.cost
#print axioms ClockDerivative.tag_cost

end
end Landau.Sharp
