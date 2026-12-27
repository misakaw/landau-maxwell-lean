module
public import Sharp.TagCombine
public import Sharp.ProjectedWork
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


open Landau.Velocity.Atom

def clockProjection (μ : Measure (Space d)) (t : ℝ) (i : Fin d) :=
  clockVarHalf μ t i / clockVar μ t i

/-- A directional upper bound involving the actual kernel information
estimates and deterministic one-dimensional integrals. -/
def clockPrice (hd : 2 ≤ d) (hs : Standard μ) (t : ℝ) (I A : Space d) :=
  ∑ i, (clockProjection μ t i + Real.sqrt (I i - 1/clockVar μ t i) *
    Real.sqrt (clockResidual hd hs t i (A i)))

variable {ι : Type*} [Fintype ι] [NeZero d] {E : Experiment d} {A : Cloud ι d}
  {Y V : World d → Space d} {u : ι → Space d → ℝ}

theorem TagFamily.center_coordinate
    (h : TagFamily E A (clockPosition E A.start t) u) (i : Fin d) :
    (∫ p, tagSystem A (clockPosition E A.start t) u (.inl i) p *
        clockCentered E A.start t p i ∂E.P.prod A.start) = 1 := by
  have he := (h.coordinate i).sub ((h.orthogonal i).scale (Real.exp (-2*t)))
  rw [mul_zero,sub_zero] at he
  rw [← he.value]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  unfold clockCentered
  ring

theorem TagFamily.center_velocity (h : TagFamily E A Y u) (t : ℝ)
    (hv : ∀ i, MemLp (fun p => V p i) 2 (E.P.prod A.start)) :
    tangentPair (E.P.prod A.start) (tagSystem A Y u) V =
      tangentPair (E.P.prod A.start) (tagSystem A Y u) (clockCenteredV V t) := by
  unfold tangentPair
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs := (h.scores (.inl i)).1
  have ha : Mean (E.P.prod A.start)
      (∫ p, tagSystem A Y u (.inl i) p*V p i ∂E.P.prod A.start)
      (fun p => tagSystem A Y u (.inl i) p*V p i) := ⟨hs.integrable_mul (hv i),rfl⟩
  have hb := ha.add ((h.orthogonal i).scale (2*Real.exp (-2*t)))
  rw [mul_zero,add_zero] at hb
  refine (hb.congr ?_).value.symm
  intro p
  unfold clockCenteredV
  ring

def tagInfo (A : Cloud ι d) (u : ι → Space d → ℝ) (i : Fin d) :=
  ∑ k, A.p k * info (u k) i

theorem tag_price (E : Experiment d) (hv : MomentFlow ν) (he : ν 0 = A.start)
    (hs : Standard A.start) (ht : 0 < t) (hu : TagLogs A t u)
    {I : Space d} (hI : ∀ i, tagInfo A u i ≤ I i) (B : Space d) :
    dissipationAt ν t ≤ clockPrice hv.dim hs t I B := by
  obtain ⟨V,h⟩ := clock_derivative_exists E hv he ht
  have hf := hu.family E hv.dim hs ht
  apply (h.tagged_upper hv he ht hu).trans
  rw [hf.center_velocity t h.1]
  unfold tangentPair clockPrice
  refine Finset.sum_le_sum fun i _ => ?_
  have hx : MemLp (fun p => clockCentered E A.start t p i) 2 (E.P.prod A.start) :=
    (clock_mem E hv he ht i).sub ((clock_label_mem E hs i).const_mul (Real.exp (-2*t)))
  have hy : MemLp (fun p => clockCenteredV V t p i) 2 (E.P.prod A.start) :=
    (h.1 i).add ((clock_label_mem E hs i).const_mul (2*Real.exp (-2*t)))
  have hi : (∫ p, tagSystem A (clockPosition E A.start t) u (.inl i) p ^ 2
      ∂E.P.prod A.start) ≤ I i :=
    by
      rw [(hf.energy (.inl i)).value]
      refine le_trans (le_of_eq ?_) (hI i)
      exact Finset.sum_congr rfl fun k _ =>
        congrArg (A.p k * ·) (mean_energy ((hu k).1.field (.inl i))).value
  have hh := projected_work (clockVar_pos hv.dim hs ht i)
    (hf.scores (.inl i)).1 hx hy (hf.center_coordinate i)
    (clock_center_variance E hv he ht i).value hi (B i)
  rw [(h.center_covariance hv he ht i).value,(h.center_residual hv he hs ht i (B i)).value] at hh
  exact hh

#print axioms tag_price

end
end Landau.Sharp
