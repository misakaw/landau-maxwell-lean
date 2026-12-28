module
public import Sharp.PlaneTilt28Law
public import Sharp.PlanePoint28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneTilt

open PlaneMix PlaneAxis PlaneBox PlaneHeat

variable {x y p : ℝ}


open Landau.Dynamics Landau.Velocity.Atom Landau.Paper.TwoBeamAudit
variable {ε δ : ℝ} {j : Fin 2} {v : Space 2}
variable {ι : Type*} [Fintype ι] {A : Cloud ι 2}

theorem one_bad_label (P : Experiment 2) (ht : 0 < t) (hs : Standard A.start)
    (hx : 5*ε/3 < scale t) (hδ : ε < diffusivity A.start j)
    (hw : PlaneHeat.Window (scale t) (diffusivity A.start j))
    (hv : 3 < ScaledD (P.pathLaw A.start) t) :
    ∃ k : ι, Screen ε j t (diffusivity A.start j) (A.z k) := by
  have hj : diffusivity A.start j ≤ 1 := hw.2.2.2.le.trans (by norm_num)
  obtain ⟨k,hk⟩ := simple_witness P ht hs hj hv
  have hd := (violation P ht hs hj hv).1
  have hu := (heading hd).1.trans cutoff_upper
  have hp := Shift.dilation_diff le_rfl hs ht hu j (A.z k) zero_le_one
  have hb := PlanePoint.dilation_deriv_sq_le A.start hs j ht hu (A.z k)
  rw [point_identity hs (j:=j) rfl] at hk hp hb
  exact ⟨k,screen_of_speed ht hx hδ hw hp hk (hb.trans_eq (by ring))⟩

/-- This remains a six-atom production test. The screen on a single atom
discards configurations that cannot witness a strict violation. -/
def Restricted (P : Experiment 2) (ε : ℝ) : Prop :=
  ∀ m : ℕ, m ≤ 6 → ∀ A : Cloud (Fin m) 2, Standard A.start →
    ∀ t : ℝ, ∀ j : Fin 2,
      (∀ i, diffusivity A.start j ≤ diffusivity A.start i) →
      ∀ k : Fin m, Screen ε j t (diffusivity A.start j) (A.z k) →
        ScaledD (P.pathLaw A.start) t ≤ 3

theorem restricted_iff (P : Experiment 2) (ε : ℝ) :
    LocalTest P ε ↔ Restricted P ε := by
  constructor
  · intro h m hm A hs t j hj k ha
    exact h m hm A hs t ha.time ha.left j hj ha.inner ha.region
  intro h m hm A hs t ht hx j hj hδ hw
  by_contra! hv
  obtain ⟨k,hk⟩ := one_bad_label P ht hs hx hδ hw hv
  exact hv.not_ge (h m hm A hs t j hj k hk)

theorem exact_test :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ P : Experiment 2,
      Twin.bestConstant 2 = 3 ↔ Restricted P ε := by
  obtain ⟨ε,he,he',h⟩ := Planar.six_point
  exact ⟨ε,he,he',fun P => (h P).trans (restricted_iff P ε)⟩

theorem exact_physical :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ P : Experiment 2,
      (∀ f : ℝ → Paper.V 2 → ℝ, testData f → ∀ t : ℝ, 0 < t →
        ENNReal.ofReal (Real.exp (2*t)-1) * Paper.production (f t) ≤ 3) ↔ Restricted P ε := by
  obtain ⟨ε,he,he',h⟩ := Planar.physical
  exact ⟨ε,he,he',fun P => (h P).trans (restricted_iff P ε)⟩

theorem obstruction :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ (Twin.bestConstant 2 ≠ 3 →
      ∃ j : Fin 2, ∃ t δ : ℝ, ∃ v : Space 2, Screen ε j t δ v) := by
  obtain ⟨ε,he,he',h⟩ := exact_test
  obtain ⟨P,_,_,_⟩ := universal_realization (d:=2) le_rfl
  refine ⟨ε,he,he',fun hn => ?_⟩
  by_contra hh
  exact hn ((h P).mpr fun _ _ A _ t j _ k hk =>
    (hh ⟨j,t,_,A.z k,hk⟩).elim)

#print axioms exact_test
#print axioms exact_physical
#print axioms obstruction

end PlaneTilt

end
end Landau.Sharp
