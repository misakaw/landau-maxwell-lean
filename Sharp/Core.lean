module
public import Sharp.PhysicalProfile
public import Sharp.WalkBound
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


def CoreWindow (μ : Measure (Space d)) (t : ℝ) : Prop :=
  0 < t ∧ t ≤ uniformTime ∧ ∃ i,
    middleTemp d < diagonal μ i ∧ diffusivity μ i < firstWidth d t ∧
    16*diffusivity μ i - (8/3)*(diffusivity μ i)^2 < 9*((d:ℝ)/order d)^2

theorem outside_core (hv : MomentFlow ν) (ht : 0 < t) (hl : t ≤ uniformTime)
    (hc : ¬CoreWindow (ν 0) t) : ScaledD ν t ≤ (d:ℝ)+1 := by
  have hd := hv.dim
  have : NeZero d := ⟨by omega⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (diffusivity (ν 0))
    Finset.univ_nonempty
  have hm (j) := hi j (Finset.mem_univ _)
  have hq := order_pos hd
  by_cases he : diagonal (ν 0) i ≤ middleTemp d
  · apply middle_cap hv ht
    intro j
    have hh := hm j
    rw [diffusivity,diffusivity,div_le_div_iff_of_pos_right hq] at hh
    linarith
  by_cases hf : firstWidth d t ≤ diffusivity (ν 0) i
  · exact physical_first hv ht (fun j => hf.trans (hm j))
  have hg : 9*((d:ℝ)/order d)^2 ≤
      16*diffusivity (ν 0) i - (8/3)*(diffusivity (ν 0) i)^2 :=
    le_of_not_gt (fun h => hc ⟨ht,hl,i,lt_of_not_ge he,lt_of_not_ge hf,h⟩)
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hs : 0 < 9*((d:ℝ)/order d)^2 := by positivity
  exact physical_all_band hv ht (by nlinarith [sq_nonneg (diffusivity (ν 0) i)]) hm hg

def CoreCap [NeZero d] (E : Experiment d) : Prop :=
  ∀ μ : Measure (Space d), Standard μ → FewAtoms μ →
    ∀ t, CoreWindow μ t → ScaledD (E.pathLaw μ) t ≤ (d:ℝ)+1

theorem core_iff [NeZero d] (E : Experiment d) (hd : 2 ≤ d) :
    Twin.bestConstant d = (d:ℝ)+1 ↔ CoreCap E := by
  constructor
  · exact fun h μ hs ha τ hr => (realization_iff hd (local_weights d) E).mp h μ hs ha.bounded τ hr.1
  intro h
  apply (atomic_iff E hd).mpr
  intro μ hs ha τ hr
  have := hs.prob
  obtain ⟨hv,he⟩ := E.velocity_solution hs hd
  have hshort (x) (ht : 0 < x) (hl : x ≤ uniformTime) :
      ScaledD (E.pathLaw μ) x ≤ (d:ℝ)+1 := by
    by_cases hx : CoreWindow μ x
    · exact h μ hs ha x hx
    apply outside_core hv ht hl
    rwa [he]
  rcases le_total τ uniformTime with ho | ho
  · exact hshort τ hr.1 ho
  exact uniform_continue hv le_rfl ho (hshort _ uniformTime_pos le_rfl)

def CoreTests (d : ℕ) [NeZero d] : Prop :=
  ∀ μ : Measure (Space d), Standard μ → FewAtoms μ →
    ∀ t, CoreWindow μ t → WalkBound μ t ((d:ℝ)+1)

theorem core_tests_iff {d : ℕ} (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    Twin.bestConstant d = (d:ℝ)+1 ↔ CoreTests d := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  change Twin.bestConstant d = (d:ℝ)+1 ↔ CoreTests d
  rw [core_iff E hd]
  constructor
  · exact fun h ρ hs ha τ hw => (walk_iff E hd hs hw.1 _).mp (h ρ hs ha τ hw)
  exact fun h ρ hs ha τ hw => (walk_iff E hd hs hw.1 _).mpr (h ρ hs ha τ hw)

#print axioms outside_core
#print axioms core_iff
#print axioms core_tests_iff

end
end Landau.Sharp
