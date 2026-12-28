module
public import Sharp.Lift28Hull
public import Sharp.PeakReduce28
public import Landau.AtomCloud
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Lift

open Landau.Velocity.Atom

variable {ι : Type} [Fintype ι]

/-- Exact integration of finitely many unbounded continuous statistics
on the original law. The number of atoms depends only on the number of
statistics, and no truncation of their values is made. -/
theorem match_all [IsProbabilityMeasure μ] {F : Space d → ι → ℝ}
    (hf : Continuous F) (hi : Integrable F μ) :
    ∃ (I : Type) (_ : Fintype I) (C : Cloud I d),
      Fintype.card I ≤ Fintype.card ι + 1 ∧
      ∀ j, (∫ x, F x j ∂C.start) = ∫ x, F x j ∂μ := by
  classical
  obtain ⟨I,hI,z,p,hz,ha,hp,ht,he⟩ :=
    eq_pos_convex_span_of_mem_convexHull (hull hf hi)
  have hh (i : I) : ∃ x, F x = z i := hz (Set.mem_range_self i)
  choose X hX using hh
  have hinj : Function.Injective X := by
    intro i j hij
    apply ha.injective
    rw [← hX,← hX,hij]
  let C : Cloud I d := ⟨X,p,hinj,hp,ht⟩
  have hc : Fintype.card I ≤ Fintype.card ι + 1 := by
    calc
      _ ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range z)) + 1 := ha.card_le_finrank_succ
      _ ≤ Module.finrank ℝ (ι → ℝ)+1 := Nat.add_le_add_right (Submodule.finrank_le _) 1
      _ = _ := by simp
  refine ⟨I,hI,C,hc,?_⟩
  intro j
  rw [C.integral_start]
  calc
    _ = (∑ i, p i • z i) j := by simp [C,hX]
    _ = (∫ x, F x ∂μ) j := congrArg (fun v : ι → ℝ => v j) he
    _ = _ := by simpa using ((ContinuousLinearMap.proj (R := ℝ) j).integral_comp_comm hi).symm

abbrev Index (d : ℕ) (ι : Type) := (Fin d ⊕ Sym2 (Fin d)) ⊕ ι

def feature (g : ι → Space d → ℝ) (x : Space d) : Index d ι → ℝ
  | .inl j => symMomentFeature x (.inl j)
  | .inr i => g i x

theorem preserve (hn : Standard μ) {g : ι → Space d → ℝ}
    (hc : ∀ i, Continuous (g i)) (hi : ∀ i, Integrable (g i) μ) :
    ∃ (I : Type) (_ : Fintype I) (C : Cloud I d),
      Fintype.card I ≤ d+d*(d+1)/2+Fintype.card ι+1 ∧ Standard C.start ∧
      (∀ i, diagonal C.start i = diagonal μ i) ∧
      (∀ j, (∫ x, g j x ∂C.start) = ∫ x, g j x ∂μ) := by
  have : IsProbabilityMeasure μ := hn.prob
  have hF : Continuous (feature g) := by
    rw [continuous_pi_iff]
    rintro (j|i)
    · exact continuous_pi_iff.mp continuous_symMomentFeature (.inl j)
    · exact hc i
  have hI : Integrable (feature g) μ := by
    apply integrable_pi_iff.mpr
    rintro ((i|q)|j)
    · exact (hn.velocity i).integrable (by norm_num)
    · induction q using Sym2.inductionOn with
      | mk i j => exact (hn.mean_raw i j).integrable
    · exact hi j
  obtain ⟨I,hI,C,hcard,hq⟩ := match_all hF hI
  have hs (i j : Fin d) : rawMoment C.start i j = rawMoment μ i j :=
    hq (.inl (.inr s(i,j)))
  refine ⟨I,hI,C,?_,?_,fun i => hs i i,fun j => hq (.inr j)⟩
  · have hu := symQuadratureIndex_card_formula d
    simp only [SymQuadratureIndex,Fintype.card_sum,Fintype.card_unit] at hu
    simp only [Index,Fintype.card_sum] at hcard
    omega
  exact ⟨C.start_second,C.start_prob,
    fun i => (hq (.inl (.inl i))).trans (hn.centered i),
    fun i j hij => (hs i j).trans (hn.diagonalized i j hij),
    (Finset.sum_congr rfl fun i _ => hs i i).trans hn.trace⟩

#print axioms match_all
#print axioms preserve

end Lift

end
end Landau.Sharp
