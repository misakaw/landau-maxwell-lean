module
public import Sharp.Charge28Maximum
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Prompt
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ : ℝ}

open Landau.Velocity.Walk

def FiniteTest (E : Experiment 3) (a b : ℝ) : Prop :=
  ∀ m : ℕ, m ≤ 10 → ∀ A : Cloud (Fin m) 3, Standard A.start →
    ∀ k, MinDiffusion A.start (diffusivity A.start k) →
      b < diffusivity A.start k → ∀ t, a < t → inside t (diffusivity A.start k) →
        ScaledD (E.pathLaw A.start) t ≤ 4

theorem Charges.finite_iff (hc : Charges) (ha : Early.Window a b) (E : Experiment 3) :
    Twin.bestConstant 3 = 4 ↔ FiniteTest E a b := by
  rw [ha.equivalence E]
  constructor
  · intro h m hm A hA k hk hd t ht hs
    have hδ := hs.2.2.trans_le (ceiling t)
    have hg : t ≤ Three.gate := by
      by_contra! he
      have hl := Axial.timeX_mono he.le
      rw [Three.gate_time] at hl
      linarith only [hs.1,hl]
    exact h m hm A hA k hk ⟨hd,by linarith only [hδ]⟩ t ⟨ht,hg⟩
  intro h m hm A hA k hk hd t ht
  by_cases hs : inside t (diffusivity A.start k)
  · exact h m hm A hA k hk hd.1 _ ht.1 hs
  have : IsProbabilityMeasure A.start := hA.prob
  obtain ⟨hξ,he⟩ := E.velocity_solution hA Early.h3
  apply hc.frame (k:=k) hξ (by rw [he];exact hk) (ha.time.trans ht.1)
  rw [he]
  exact escape.mp hs

theorem Charges.witness (hc : Charges) (ha : Early.Window a b) (E : Experiment 3) :
    4 < Twin.bestConstant 3 ↔
      ∃ m : ℕ, m ≤ 10 ∧ ∃ (A : Cloud (Fin m) 3) (k : Fin 3) (t : ℝ),
        Standard A.start ∧ MinDiffusion A.start (diffusivity A.start k) ∧
        b < diffusivity A.start k ∧ a < t ∧ inside t (diffusivity A.start k) ∧
        4 < ScaledD (E.pathLaw A.start) t := by
  have hl := scores_upper ha.time (four_mem a b)
  rw [lt_iff_le_and_ne, and_iff_right hl, ne_comm, ne_eq, hc.finite_iff ha E]
  unfold FiniteTest
  push Not
  constructor
  · rintro ⟨m,hm,A,hA,k,hk,hd,t,ht,hs,hb⟩
    exact ⟨m,hm,A,k,t,hA,hk,hd,ht,hs,hb⟩
  rintro ⟨m,hm,A,k,t,hA,hk,hd,ht,hs,hb⟩
  exact ⟨m,hm,A,hA,k,hk,hd,t,ht,hs,hb⟩

#print axioms Charges.finite_iff
#print axioms Charges.witness

end Prompt

end Dual

end
end Landau.Sharp
