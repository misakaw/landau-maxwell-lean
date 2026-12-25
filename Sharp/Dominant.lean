module
public import Sharp.Transition
public import Sharp.HalfCap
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


theorem pair_trace {μ : Measure (Space d)} (hs : Standard μ)
    {i j : Fin d} (hij : j ≠ i) : diagonal μ j ≤ (d:ℝ)-diagonal μ i := by
  have hh := Finset.single_le_sum (s := Finset.univ.erase i) (f := diagonal μ)
    (fun k _ => hs.diag_nonneg k) (Finset.mem_erase.mpr ⟨hij,Finset.mem_univ _⟩)
  have he := Finset.add_sum_erase Finset.univ (diagonal μ) (Finset.mem_univ i)
  rw [hs.trace] at he
  linarith only [hh,he]

/-- A unique direction carries more than half the initial energy.
Its diffusivity can still be arbitrarily small. -/
def DominantWindow (μ : Measure (Space d)) (t : ℝ) : Prop :=
  0 < t ∧ t ≤ uniformTime ∧
  (d = 2 → scale t < 7/12) ∧ (d = 3 → scale t < 7/8) ∧
  ∃ i, (d:ℝ)/2 < diagonal μ i ∧
    0 < diffusivity μ i ∧ diffusivity μ i < width d ∧
    diffusivity μ i < rampWidth d t ∧
    ∀ j, j ≠ i → diagonal μ j ≤ (d:ℝ)-diagonal μ i

theorem dominant_needed (hv : MomentFlow ν) (hw : Transition (ν 0) t)
    (hi : InteriorData (ν 0)) (hh : (d:ℝ)+1 < ScaledD ν t) :
    DominantWindow (ν 0) t := by
  obtain ⟨⟨⟨ht,hl,_⟩,_,h₂,h₃⟩,j,hj⟩ := hw
  have hs := hv.normal 0 le_rfl
  have hq := order_pos hv.dim
  have hex : ∃ i, (d:ℝ)/2 < diagonal (ν 0) i := by
    by_contra! hn
    exact hh.not_ge (half_cap hv ht hn)
  obtain ⟨i,hi'⟩ := hex
  have hm : diagonal (ν 0) j ≤ diagonal (ν 0) i := by
    by_cases hj' : j=i
    · exact hj' ▸ le_refl _
    linarith only [hi',pair_trace hs hj']
  have h := max_lt_iff.mp (lt_of_lt_of_le hj hm)
  refine ⟨ht,hl,h₂,h₃,i,hi',(hi i).2,?_,?_,fun _ hji => pair_trace hs hji⟩
  · rw [diffusivity,div_lt_iff₀ hq]
    linarith only [h.1]
  rw [diffusivity,div_lt_iff₀ hq,rampWidth,mul_right_comm,div_mul_cancel₀ _ hq.ne',scale]
  linarith only [h.2]

theorem dominant_failure [NeZero d] (E : Experiment d) (hd : 2 ≤ d) :
    Twin.bestConstant d ≠ (d:ℝ)+1 ↔
    ∃ μ : Measure (Space d), Standard μ ∧ FewAtoms μ ∧ InteriorData μ ∧
      ∃ τ : ℝ, DominantWindow μ τ ∧ (d:ℝ)+1 < ScaledD (E.pathLaw μ) τ := by
  constructor
  · intro hn
    obtain ⟨μ,hs,ha,hi,τ,hw,hh⟩ := (transition_failure E hd).mp hn
    have := hs.prob
    obtain ⟨hv,he⟩ := E.velocity_solution hs hd
    have h := dominant_needed hv (he.symm ▸ hw) (he.symm ▸ hi) hh
    rw [he] at h
    exact ⟨μ,hs,ha,hi,τ,h,hh⟩
  rintro ⟨μ,hs,_,_,τ,hw,hh⟩ he
  have := hs.prob
  have hv := (E.velocity_solution hs hd).1
  have hc := (supremum_iff (d := d) (C := (d:ℝ)+1) hd).mp he.le _ hv τ hw.1
  exact hh.not_ge hc

def DominantTests (d : ℕ) [NeZero d] : Prop :=
  ∀ μ : Measure (Space d), Standard μ → FewAtoms μ → InteriorData μ →
    ∀ τ, DominantWindow μ τ → WalkBound μ τ ((d:ℝ)+1)

theorem dominant_iff {d : ℕ} (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    Twin.bestConstant d = (d:ℝ)+1 ↔ DominantTests d := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  constructor
  · intro he μ hs _ _ τ hτ
    have := hs.prob
    have hv := (E.velocity_solution hs hd).1
    exact (walk_iff E hd hs hτ.1 _).mp ((supremum_iff hd).mp he.le _ hv τ hτ.1)
  intro h
  by_contra hn
  obtain ⟨μ,hs,ha,hi,τ,hτ,hh⟩ := (dominant_failure E hd).mp hn
  exact hh.not_ge ((walk_iff E hd hs hτ.1 _).mpr (h μ hs ha hi τ hτ))

#print axioms dominant_needed
#print axioms dominant_failure
#print axioms dominant_iff

end
end Landau.Sharp
