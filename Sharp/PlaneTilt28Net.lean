module
public import Sharp.PlaneTilt28Compact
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


open Landau.Dynamics Landau.Velocity.Atom
variable {ε δ ρ : ℝ} {j : Fin 2} {v : Space 2}

/-- A finite net with centres in the prescribed compact region. -/
def Net (ε : ℝ) (j : Fin 2) (ρ : ℝ) (S : Set Parameters) : Prop :=
  S.Finite ∧ S ⊆ admissible ε j ∧
    ∀ p ∈ admissible ε j, ∃ q ∈ S, dist p q < ρ

theorem net_exists (ε : ℝ) (j : Fin 2) (hρ : 0 < ρ) : ∃ S, Net ε j ρ S := by
  obtain ⟨S,hs,hf,hc⟩ := finite_cover_balls_of_compact (admissible_compact ε j) hρ
  refine ⟨S,hf,hs,fun p hp => ?_⟩
  obtain ⟨q,hq⟩ := mem_iUnion.mp (hc hp)
  obtain ⟨hu,hd⟩ := mem_iUnion.mp hq
  exact ⟨q,hu,hd⟩

/-- The modulus depends on the region and on the step, never on a
candidate counterexample or on the locations of the chosen net points. -/
def Accurate (ε : ℝ) (j : Fin 2) (h ρ : ℝ) : Prop :=
  ∀ p ∈ admissible ε j, ∀ q ∈ admissible ε j, dist p q < ρ →
    |excess j h p - excess j h q| < h*ε/40

theorem resolution (hε : 0 < ε) (j : Fin 2) (hh : 0 < h) :
    ∃ ρ : ℝ, 0 < ρ ∧ Accurate ε j h ρ := by
  have hu := (admissible_compact ε j).uniformContinuousOn_of_continuous
    (continuous_excess hε j h)
  obtain ⟨ρ,hρ,he⟩ := Metric.uniformContinuousOn_iff.mp hu (h*ε/40) (by positivity)
  exact ⟨ρ,hρ,fun p hp q hq hd => by simpa only [Real.dist_eq] using he p hp q hq hd⟩

theorem Screen.sample (ha : Screen ε j t δ v) (hε : 0 < ε) (hr : Steps r)
    (hh : h ∈ Ioc 0 r) (hc : Accurate ε j h ρ) {S : Set Parameters}
    (hn : Net ε j ρ S) : ∃ q ∈ S, h*ε/8 < excess j h q := by
  have hp := ha.admissible_mem hε
  obtain ⟨q,hq,hd⟩ := hn.2.2 _ hp
  have he := (abs_lt.mp (hc _ hp q (hn.2.1 hq) hd)).2
  exact ⟨q,hq,by linarith only [he,ha.excess_gt hε hr hh]⟩

/-- The finite test is sufficient. A failed sample test alone is not
a counterexample to the production inequality. -/
def FiniteTest (ε h : ℝ) : Prop := ∀ j : Fin 2, ∃ ρ : ℝ, 0 < ρ ∧ Accurate ε j h ρ ∧
  ∃ S : Set Parameters, Net ε j ρ S ∧ ∀ q ∈ S, excess j h q ≤ h*ε/8

theorem sample_criterion :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ r : ℝ, Steps r → ∀ h ∈ Ioc 0 r,
      (∀ j : Fin 2, ∃ ρ : ℝ, 0 < ρ ∧ Accurate ε j h ρ ∧ ∃ S, Net ε j ρ S) ∧
      (FiniteTest ε h → Twin.bestConstant 2 = 3) := by
  obtain ⟨ε,hε,he,ho⟩ := obstruction
  refine ⟨ε,hε,he,fun r hr h hh => ⟨?_,?_⟩⟩
  · intro j
    obtain ⟨ρ,hρ,hc⟩ := resolution hε j hh.1
    exact ⟨ρ,hρ,hc,net_exists ε j hρ⟩
  intro hf
  by_contra hn
  obtain ⟨j,t,δ,v,ha⟩ := ho hn
  obtain ⟨ρ,_,hc,S,hs,hS⟩ := hf j
  obtain ⟨q,hq,hq'⟩ := ha.sample hε hr hh hc hs
  exact hq'.not_ge (hS q hq)

#print axioms sample_criterion

end PlaneTilt

end
end Landau.Sharp
