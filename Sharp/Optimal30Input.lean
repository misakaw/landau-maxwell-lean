module
public import Sharp.Optimal30Match
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Optimal
variable {d : ℕ}

open Landau.Velocity.Walk Landau.Dynamics Landau.Paper Landau.Paper.TwoBeamAudit
variable {ν : Curve d} {t C : ℝ} {f : ℝ → V d → ℝ}
variable {g : V d → ℝ} {u : ℝ → V d → ℝ}

/-- Only the initial density is quantified here. -/
def Data (g : V d → ℝ) : Prop :=
  ContDiff ℝ ∞ g ∧ (∀ x, 0 < g x) ∧ (∫ x, g x) = 1 ∧
  (∀ i, (∫ x, g x * x i) = 0) ∧ (∫ x, g x * Paper.radiusSq x) = d

/-- The two nonzero integrals rule out the default value of a
nonintegrable Bochner integral. -/
theorem Data.admissible (hg : Data g) (hd : 2 ≤ d) : Paper.Admissible g := by
  obtain ⟨_,hp,hu,_,he⟩ := hg
  refine ⟨Eventually.of_forall fun x => (hp x).le,?_,?_⟩
  · by_contra h
    rw [integral_undef h] at hu
    norm_num at hu
  by_contra h
  rw [integral_undef h] at he
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  exact hd'.ne he

/-- Every admissible density occurs as the exact time-zero slice of a
test path. Uniqueness is up to equality almost everywhere in velocity
at every nonnegative time. -/
theorem Data.realize (hg : Data g) (hd : 2 ≤ d) :
    ∃ f : ℝ → V d → ℝ, f 0 = g ∧ testData f ∧
      ∀ u, Paper.Solution u g → ∀ s, 0 ≤ s → f s =ᵐ[volume] u s := by
  have ha := hg.admissible hd
  obtain ⟨hs,hp,hu,hm,he⟩ := hg
  have hmass : 0 < ∫ x, g x := by rw [hu]; exact zero_lt_one
  obtain ⟨u,hw,hj,_,huniq⟩ := (Paper.admissible_iff.mp ha).solve hd hmass
  have hw' := (Paper.solution_iff hd).mpr hw
  let f : ℝ → V d → ℝ := fun s x => if s = 0 then g x else u s x
  have h₀ : f 0 = g := by ext x; simp [f]
  have hsames (s : ℝ) (_h : 0 ≤ s) : f s =ᵐ[volume] u s := by
    by_cases h : s = 0
    · rw [h,h₀]
      exact hw'.initial.symm
    simp only [f,h,↓reduceIte]
    exact Filter.EventuallyEq.rfl
  have hj' : Measurable (Function.uncurry f) := by
    change Measurable (fun p : ℝ × V d => if p.1 = 0 then g p.2 else u p.1 p.2)
    exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      (hs.continuous.measurable.comp measurable_snd) hj
  have hf := (Article.weak_iff.mpr hw').change_version (u := f) hj'.aemeasurable hsames
  refine ⟨f,h₀,?_,fun v hv s ht => (hsames s ht).trans
    (huniq v ((Paper.solution_iff hd).mp hv) s ht)⟩
  rw [testData,h₀]
  exact ⟨Article.weak_iff.mp hf,hs,hp,hu,hm,he⟩

theorem data_iff (hd : 2 ≤ d) :
    Data g ↔ ∃ f : ℝ → V d → ℝ, f 0 = g ∧ testData f := by
  constructor
  · intro hg
    obtain ⟨f,h₀,hf,_⟩ := hg.realize hd
    exact ⟨f,h₀,hf⟩
  rintro ⟨f,rfl,hf⟩
  exact hf.2

#print axioms Data.admissible
#print axioms Data.realize
#print axioms data_iff

end Optimal
end
end Landau.Sharp
