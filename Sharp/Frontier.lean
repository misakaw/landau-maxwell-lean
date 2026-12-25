module
public import Sharp.HighStrip
public import Sharp.SmallStrips
public import Sharp.FixedBounds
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


def width (d : ℕ) : ℝ := if d = 2 then 31/100 else if d = 3 then 2/5 else 3/5

theorem wide_cap (hv : MomentFlow ν) (ht : 0 < t)
    (h : ∀ i, width d ≤ diffusivity (ν 0) i) : ScaledD ν t ≤ (d:ℝ)+1 := by
  have hd := hv.dim
  by_cases h₂ : d = 2
  · subst d
    rw [show width 2 = 31/100 by norm_num [width] ] at h
    norm_num
    exact strip_two hv ht (min_of_lower hv (by norm_num) h)
  by_cases h₃ : d = 3
  · subst d
    norm_num [width] at h ⊢
    exact strip_three hv ht (min_of_lower hv (by norm_num) h)
  simp only [width,ite_eq_right h₂,ite_eq_right h₃] at h
  exact strip_high (by omega) hv ht (min_of_lower hv (by norm_num) h)

theorem temperature_cap (hv : MomentFlow ν) (ht : 0 < t)
    (h : ∀ i, diagonal (ν 0) i ≤ (d:ℝ)-width d*order d) :
    ScaledD ν t ≤ (d:ℝ)+1 := by
  apply wide_cap hv ht
  intro i
  rw [diffusivity,le_div_iff₀ (order_pos hv.dim)]
  linarith only [h i]

def Frontier (μ : Measure (Space d)) (t : ℝ) : Prop :=
  CoreWindow μ t ∧ (∃ i, diffusivity μ i < width d) ∧
  (d = 2 → scale t < 7/12) ∧ (d = 3 → scale t < 7/8)

theorem frontier_needed (hv : MomentFlow ν) (hw : CoreWindow (ν 0) t)
    (hh : (d:ℝ)+1 < ScaledD ν t) : Frontier (ν 0) t := by
  refine ⟨hw,?_,?_,?_⟩
  · by_contra! h
    exact hh.not_ge (wide_cap hv hw.1 h)
  · intro hd
    subst d
    by_contra! hs
    have h := plane_cap hv.toNormalizedWeak.toWeak (hv.normal 0 le_rfl).normalized hw.1 hs
    norm_num at hh
    exact hh.not_ge h
  intro hd
  subst d
  by_contra! hs
  have h := space_cap hv.toNormalizedWeak.toWeak (hv.normal 0 le_rfl).normalized hw.1 hs
  norm_num at hh
  exact hh.not_ge h

theorem frontier_failure [NeZero d] (E : Experiment d) (hd : 2 ≤ d) :
    Twin.bestConstant d ≠ (d:ℝ)+1 ↔
    ∃ μ : Measure (Space d), Standard μ ∧ FewAtoms μ ∧ InteriorData μ ∧
      ∃ τ : ℝ, Frontier μ τ ∧ (d:ℝ)+1 < ScaledD (E.pathLaw μ) τ := by
  rw [interior_failure E hd]
  constructor
  · rintro ⟨μ,hs,ha,hi,τ,hw,hh⟩
    have := hs.prob
    obtain ⟨hv,he⟩ := E.velocity_solution hs hd
    have h := frontier_needed hv (he.symm ▸ hw) hh
    rw [he] at h
    exact ⟨μ,hs,ha,hi,τ,h,hh⟩
  rintro ⟨μ,hs,ha,hi,τ,hw,hh⟩
  exact ⟨μ,hs,ha,hi,τ,hw.1,hh⟩

def FrontierTests (d : ℕ) [NeZero d] : Prop :=
  ∀ μ : Measure (Space d), Standard μ → FewAtoms μ → InteriorData μ →
    ∀ τ, Frontier μ τ → WalkBound μ τ ((d:ℝ)+1)

/-- A reduction of the same real supremum. Both directions include
the original class of data, with no uniform lower covariance bound. -/
theorem frontier_iff {d : ℕ} (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    Twin.bestConstant d = (d:ℝ)+1 ↔ FrontierTests d := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  constructor
  · exact fun h μ hs ha hi τ hτ => (interior_tests_iff hd).mp h μ hs ha hi τ hτ.1
  intro h
  by_contra hn
  obtain ⟨μ,hs,ha,hi,τ,hτ,hh⟩ := (frontier_failure E hd).mp hn
  exact hh.not_ge ((walk_iff E hd hs hτ.1.1 _).mpr (h μ hs ha hi τ hτ))

#print axioms temperature_cap
#print axioms frontier_failure
#print axioms frontier_iff

end
end Landau.Sharp
