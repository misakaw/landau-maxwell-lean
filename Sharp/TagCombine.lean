module
public import Sharp.TagScores
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


open Landau.Velocity.Atom

variable {ι : Type*} [Fintype ι] [NeZero d] {E : Experiment d} {A : Cloud ι d}
  {Y V : World d → Space d} {u : ι → Space d → ℝ}

theorem tag_sum_integrals {γ : Type*} [Fintype γ]
    {f : γ → World d → ℝ} {g : ι → γ → World d → ℝ}
    (h : ∀ k j, Integrable (g k j) (A.atAtom E k))
    (he : ∀ k j, f j =ᵐ[A.atAtom E k] g k j) (w : γ → ℝ) :
    (∑ j, w j * ∫ p, f j p ∂E.P.prod A.start) =
      ∑ k, A.p k * ∑ j, w j * ∫ p, g k j p ∂A.atAtom E k := by
  have ht (j : γ) := tag_integral (v := fun k => ∫ p, g k j p ∂A.atAtom E k)
    (f := f j) fun k => ⟨(h k j).congr (he k j).symm,integral_congr_ae (he k j)⟩
  simp_rw [fun j => (ht j).value,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem TagFamily.cost (h : TagFamily E A Y u) (M : Space d) :
    scoreCost (E.P.prod A.start) M 1 (tagSystem A Y u) =
      ∑ k, A.p k * scoreCost (A.atAtom E k) M 1 (tagScore Y (u k)) := by
  refine tag_sum_integrals (f := fun c p => (tagSystem A Y u c p)^2)
    (g := fun k c p => (tagScore Y (u k) c p)^2)
    (fun k c => ((h k).1.mem (h k).2 c).integrable_sq) ?_
    (fun c => weights M (order d) c / scaling 1 c ^ 2)
  intro k c
  filter_upwards [tag_system_ae E A Y u c k] with p hp
  rw [hp]

theorem TagFamily.velocity (h : TagFamily E A Y u)
    (hm : ∀ k i, MemLp (fun p => V p i) 2 (A.atAtom E k)) :
    tangentPair (E.P.prod A.start) (tagSystem A Y u) V =
      ∑ k, A.p k * tangentPair (A.atAtom E k) (tagScore Y (u k)) V := by
  have he (k : ι) (i : Fin d) :
      (fun p => tagSystem A Y u (.inl i) p * V p i) =ᵐ[A.atAtom E k]
      (fun p => tagScore Y (u k) (.inl i) p * V p i) := by
    filter_upwards [tag_system_ae E A Y u (.inl i) k] with p hp
    rw [hp]
  simpa only [one_mul,tangentPair] using tag_sum_integrals
    (g := fun k i p => tagScore Y (u k) (.inl i) p * V p i)
    (f := fun i p => tagSystem A Y u (.inl i) p * V p i)
    (fun k i => ((h k).1.mem (h k).2 _).integrable_mul (hm k i)) he (fun _ => 1)

def TagLogs (A : Cloud ι d) (t : ℝ) (u : ι → Space d → ℝ) : Prop :=
  ∀ k, TagFields (u k) ∧ tagFlow A k t = law (u k)

theorem TagLogs.family (h : TagLogs A t u) (E : Experiment d) (hd : 2 ≤ d)
    (hs : Standard A.start) (ht : 0 < t) : TagFamily E A (clockPosition E A.start t) u := by
  intro k
  refine ⟨(h k).1,?_⟩
  rw [← (h k).2]
  exact clock_conditional E hd hs ht k

theorem ClockDerivative.tagged_upper (h : ClockDerivative E A.start t V)
    (hv : MomentFlow ν) (he : ν 0 = A.start) (ht : 0 < t) (hu : TagLogs A t u) :
    dissipationAt ν t ≤
      tangentPair (E.P.prod A.start) (tagSystem A (clockPosition E A.start t) u) V := by
  have hs : Standard A.start := he ▸ hv.normal 0 le_rfl
  have hm := hu.family E hv.dim hs ht
  have hh := score_bound hv.dim hv ht (clock_law E hv he ht) hm.scores
  rw [he,hm.cost] at hh
  rw [hm.velocity (fun k => (h.tagged hv he ht k).2.1)]
  simp_rw [fun k => h.tag_cost hv he ht k (hu k).1 (hu k).2,mul_add,
    Finset.sum_add_distrib,← Finset.sum_mul,A.total,one_mul] at hh
  linarith only [hh]

#print axioms ClockDerivative.tagged_upper

end
end Landau.Sharp
