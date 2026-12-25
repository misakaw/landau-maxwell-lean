module
public import Sharp.PersistentCost
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} {ν : Curve d} {t a b : ℝ}

variable {δ A B : ℝ}


def InteriorData (μ : Measure (Space d)) : Prop :=
  ∀ i, 0 < diagonal μ i ∧ 0 < diffusivity μ i

theorem interior_transfer {μ ρ : Measure (Space d)}
    (h : InteriorData μ) (he : ∀ i, diagonal ρ i = diagonal μ i) :
    InteriorData ρ := by
  intro i
  rw [diffusivity,he]
  exact h i

theorem interior_failure [NeZero d] (E : Experiment d) (hd : 2 ≤ d) :
    Twin.bestConstant d ≠ (d:ℝ)+1 ↔
    ∃ μ : Measure (Space d), Standard μ ∧ FewAtoms μ ∧ InteriorData μ ∧
      ∃ τ : ℝ, CoreWindow μ τ ∧ (d:ℝ)+1 < ScaledD (E.pathLaw μ) τ := by
  constructor
  · intro hn
    rw [Ne,core_iff E hd,CoreCap] at hn
    push Not at hn
    obtain ⟨ρ,hs,_,τ,hτ,hh⟩ := hn
    have := hs.prob
    have hv := (E.velocity_solution hs hd).1
    obtain ⟨x,hx,hxt,n,ha⟩ := active_before hv hτ.1 hh
    have he := ha.2.1
    rw [← regularPath_value hv hx] at he
    obtain ⟨μ,hm,hf,heq,hbad⟩ := atomic_violation E hd (regularPath_flow hv n) hx
      (by positivity) he
    have hI := interior_transfer (regularPath_strict hv n) heq
    refine ⟨μ,hm,hf,hI,x,?_,hbad⟩
    have := hm.prob
    obtain ⟨hv',h₀⟩ := E.velocity_solution hm hd
    by_contra hnone
    apply hbad.not_ge
    apply outside_core hv' hx (hxt.trans hτ.2.1)
    rwa [h₀]
  rintro ⟨μ,hs,ha,_,τ,hτ,hh⟩ h
  exact hh.not_ge ((core_iff E hd).mp h μ hs ha τ hτ)

/-- Full-rank atomic inputs suffice. No common lower eigenvalue is fixed. -/
theorem interior_tests_iff {d : ℕ} (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    Twin.bestConstant d = (d:ℝ)+1 ↔
    ∀ μ : Measure (Space d), Standard μ → FewAtoms μ → InteriorData μ →
      ∀ τ : ℝ, CoreWindow μ τ → WalkBound μ τ ((d:ℝ)+1) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  constructor
  · exact fun h μ hs ha _ τ hτ => (core_tests_iff hd).mp h μ hs ha τ hτ
  intro h
  by_contra hn
  obtain ⟨μ,hs,ha,hi,τ,hτ,hh⟩ := (interior_failure E hd).mp hn
  exact hh.not_ge ((walk_iff E hd hs hτ.1 _).mpr (h μ hs ha hi τ hτ))

#print axioms interior_failure
#print axioms interior_tests_iff

end
end Landau.Sharp
