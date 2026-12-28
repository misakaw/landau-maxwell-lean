module
public import Sharp.PlaneBox28Sharp
public import Sharp.PeakReduce28Iterate
public import Sharp.SmallWitness28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneBox

open PlaneMix PlaneAxis

variable {x y z p q w : ℝ}


open Landau.Dynamics Landau.Velocity.Atom Landau.Paper.TwoBeamAudit

/-- A finite-support test. No restrictions on the nonnegative masses
or the positions are imposed beyond standardization and the displayed window. -/
def StripTest (E : Experiment 2) (ε : ℝ) : Prop :=
  ∀ (m : ℕ), m ≤ 6 → ∀ (B : Cloud (Fin m) 2), Standard B.start →
    ∀ t : ℝ, 0 < t → 5*ε/12 < scale t → scale t < 3/10 →
      ∀ j, (∀ i, diffusivity B.start j ≤ diffusivity B.start i) →
        max ε ((scale t)^3/2) < diffusivity B.start j →
        diffusivity B.start j < min (1/6) (12/5*scale t) →
        ScaledD (E.pathLaw B.start) t ≤ 3

theorem strip_necessary (E : Experiment 2) (h : Twin.bestConstant 2 = 3) (ε : ℝ) :
    StripTest E ε := by
  intro m _ B hs t ht _ _ j _ _ _
  have hb : BddAbove (scaledSupremum 2 '' Ioi (0:ℝ)) := by
    refine ⟨Improved.bound 2, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact Improved.all_times le_rfl hr
  exact (Small.atomic_upper E le_rfl ht hs).trans ((le_csSup hb ⟨t,ht,rfl⟩).trans_eq h)

theorem strip_iff (hc : BeamComparison) (hv : ConvexComparison) (hf : Forward) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ E : Experiment 2,
      Twin.bestConstant 2 = 3 ↔ StripTest E ε := by
  obtain ⟨ε,hε,hu,h⟩ := PlaneMix.tube hc hv hf
  refine ⟨ε,hε,hu,fun E => ⟨fun he => strip_necessary E he ε,?_⟩⟩
  intro hh
  have he : (↑(2:ℕ):ℝ)+1 = 3 := by norm_num
  rw [← he]
  apply (atomic_iff E le_rfl).mpr
  intro ρ hs _ t hr
  have := hs.prob
  obtain ⟨hn,_⟩ := E.velocity_solution hs le_rfl
  have ht : 0 < t := hr.1
  by_contra! hbad
  rw [he] at hbad
  obtain ⟨m,B,hm,hB,_,hV⟩ := atomic_violation_symmetric le_rfl E hn ht (by norm_num) hbad
  have := hB.prob
  obtain ⟨hw,hw0⟩ := E.velocity_solution hB le_rfl
  have ht' : t ≤ cutoff := le_of_not_gt fun hl => hV.not_ge (later hc hv hf hw hl.le)
  obtain ⟨j,hj,hmin⟩ := principal (hw.normal 0 le_rfl)
  have ha : ε < diffusivity (E.pathLaw B.start 0) j :=
    lt_of_not_ge fun hj' => hV.not_ge (h _ hw j hj' t ht)
  have hd : ¬ Covered (scale t) (diffusivity (E.pathLaw B.start 0) j) :=
    fun hc' => hV.not_ge (covered_bound hc hv hw ht ht' hj hc')
  rw [hw0] at ha hd hmin
  simp only [Covered,not_or,not_le] at hd
  exact hV.not_ge (hh m (by norm_num at hm;exact hm) B hB t ht
    (by linarith only [ha,hd.2.2.1]) hd.2.1 j hmin (max_lt ha hd.2.2.2)
    (lt_min hd.1 hd.2.2.1))

/-- In particular this window tests the extended-real production in the
original smooth class. -/
theorem strip_physical (hc : BeamComparison) (hv : ConvexComparison) (hf : Forward) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ E : Experiment 2,
      (∀ f : ℝ → Paper.V 2 → ℝ, testData f → ∀ t : ℝ, 0 < t →
        ENNReal.ofReal (Real.exp (2*t)-1) * Paper.production (f t) ≤ 3) ↔ StripTest E ε := by
  obtain ⟨ε,hε,hu,h⟩ := strip_iff hc hv hf
  refine ⟨ε,hε,hu,fun E => ?_⟩
  have he := (Peak.physical_iff (d:=2) le_rfl).trans
    (Peak.valid_fisher_iff (d:=2) le_rfl).symm
  norm_num at he
  exact he.trans (h E)

#print axioms strip_iff
#print axioms strip_physical

end PlaneBox

end
end Landau.Sharp
