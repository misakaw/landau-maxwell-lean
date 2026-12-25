module
public import Sharp.Atoms
public import Sharp.MiddleCap
public import Sharp.Quadrature
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} [NeZero d] (E : Experiment d) {μ ρ : Measure (Space d)} {t : ℝ}


/-- No support or higher moments are imposed on the original flow. -/
theorem atomic_violation (hd : 2 ≤ d) {ν : Curve d} (hv : MomentFlow ν)
    (ht : 0 < t) {C : ℝ} (hC : 0 ≤ C) (h : C < ScaledD ν t) :
    ∃ ρ : Measure (Space d), Standard ρ ∧ FewAtoms ρ ∧
      (∀ i, diagonal ρ i = diagonal (ν 0) i) ∧ C < ScaledD (E.pathLaw ρ) t := by
  obtain ⟨σ,hσ,hb,hm,hv'⟩ := bounded_violation hd E hv ht hC h
  obtain ⟨f,hf,hg⟩ := violation_transfer E hd hσ ht hv'
  obtain ⟨ρ,hρ,ha,he,hi⟩ := exact_quadrature hσ hb hf
  refine ⟨ρ,hρ,ha,?_,hg ρ hρ he hi.ge⟩
  intro i
  rw [he]
  have hx := congrFun hm i
  rw [diffusivity,diffusivity] at hx
  have hh := (div_left_inj₀ (order_pos hd).ne').mp hx
  linarith only [hh]

def AtomicGap (E : Experiment d) : Prop :=
  ∀ ρ : Measure (Space d), Standard ρ → FewAtoms ρ →
    ∀ t, GapRegion ρ t → ScaledD (E.pathLaw ρ) t ≤ (d:ℝ)+1

theorem atomic_gap_iff (hd : 2 ≤ d) :
    Twin.bestConstant d = (d:ℝ)+1 ↔ AtomicGap E := by
  constructor
  · exact fun h ρ hs ha τ hr => atomic_necessary E hd h ρ hs ha _ hr.1
  intro h
  apply (gap_iff hd E).mpr
  intro σ hσ _ τ ht
  have := hσ.prob
  obtain ⟨hv,he⟩ := E.velocity_solution hσ hd
  by_contra! hh
  obtain ⟨ρ,hρ,ha,hm,hl⟩ := atomic_violation E hd hv ht.1.1 (by positivity) hh
  rw [he] at hm
  exact hl.not_ge (h ρ hρ ha τ ⟨ht.1.transfer hm,ht.2⟩)

theorem atomic_counterexample (hd : 2 ≤ d) :
    Twin.bestConstant d ≠ (d:ℝ)+1 ↔
      ∃ ρ : Measure (Space d), Standard ρ ∧ FewAtoms ρ ∧
        ∃ t, GapRegion ρ t ∧ (d:ℝ)+1 < ScaledD (E.pathLaw ρ) t := by
  rw [Ne,atomic_gap_iff E hd,AtomicGap]
  push Not
  rfl

theorem atomic_iff (hd : 2 ≤ d) :
    Twin.bestConstant d = (d:ℝ)+1 ↔ AtomicCap E := by
  exact ⟨atomic_necessary E hd,fun h => (atomic_gap_iff E hd).mpr
    fun ρ hs ha τ hr => h ρ hs ha τ hr.1⟩

def AtomicWindow (E : Experiment d) : Prop :=
  ∀ ρ : Measure (Space d), Standard ρ → FewAtoms ρ →
    ∀ t, Window ρ t → ScaledD (E.pathLaw ρ) t ≤ (d:ℝ)+1

theorem atomic_window_iff (hd : 2 ≤ d) :
    Twin.bestConstant d = (d:ℝ)+1 ↔ AtomicWindow E := by
  constructor
  · exact fun h ρ hs ha τ hr => atomic_necessary E hd h ρ hs ha _ hr.1.1
  intro h
  apply (window_iff hd E).mpr
  intro σ hσ _ τ ht
  have := hσ.prob
  obtain ⟨hv,he⟩ := E.velocity_solution hσ hd
  by_contra! hh
  obtain ⟨ρ,hρ,ha,hm,hl⟩ := atomic_violation E hd hv ht.1.1.1 (by positivity) hh
  rw [he] at hm
  obtain ⟨⟨hx,hy⟩,i,hi⟩ := ht
  exact hl.not_ge (h ρ hρ ha τ ⟨⟨hx.transfer hm,hy⟩,i,by rwa [hm]⟩)

#print axioms atomic_violation
#print axioms atomic_gap_iff
#print axioms atomic_iff
#print axioms atomic_counterexample
#print axioms atomic_window_iff

end
end Landau.Sharp
