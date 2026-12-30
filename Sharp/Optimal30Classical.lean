module
public import Sharp.Optimal30Match
public import Sharp.Optimal30Exact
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

/-- Independent fixed-time supremum using the article's weak equation
and classical representatives of the time slice. The three normalizations
are imposed on the initial density without diagonalizing its covariance. -/
def pairAt (d : ℕ) (s : ℝ) (D : (V d → ℝ) → (V d → V d) → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (g : ℝ → V d → ℝ) (_ : Article.Weak g (g 0) ∧ ContDiff ℝ ∞ (g 0) ∧
    (∀ x, 0 < g 0 x) ∧ Article.mass (g 0) = 1 ∧
    (∀ i, (∫ x, x i * g 0 x) = 0) ∧ Article.energy (g 0) = d)
    (h : V d → ℝ) (p : V d → V d) (_ : Article.Represents h p (g s)), D h p

theorem pair_eq (hd : 2 ≤ d) (ht : 0 < t)
    (D : (V d → ℝ) → (V d → V d) → ℝ≥0∞)
    (he : ∀ h p, Article.ClassicalScore h p → D h p = Article.classicalD h p) :
    pairAt d t D = atTime d t := by
  apply le_antisymm
  · refine iSup_le fun g => iSup_le fun hg => iSup_le fun h => iSup_le fun p =>
      iSup_le fun hr => ?_
    have hf := admissible_iff.mpr hg
    rw [he h p hr.2,((classical_value hd hf ht).2 h p hr).1]
    exact le_iSup_of_le g (le_iSup_of_le hf le_rfl)
  refine iSup_le fun g => iSup_le fun hg => ?_
  obtain ⟨⟨h,p,hr⟩,hs⟩ := classical_value hd hg ht
  unfold pairAt
  refine le_iSup_of_le g (le_iSup_of_le (admissible_iff.mp hg)
    (le_iSup_of_le h (le_iSup_of_le p (le_iSup_of_le hr ?_))))
  rw [he h p hr.2,(hs h p hr).1]

/-- The two-particle score formula and the log-product formula have the
same sharp constant, with equality of the suprema at each positive time. -/
theorem classical (hd : 2 ≤ d) :
    (∀ s, 0 < s → pairAt d s Article.classicalD = atTime d s ∧
      pairAt d s (fun h _ => Article.TabaryD h) = atTime d s) ∧
    (⨆ (s : ℝ) (_ : 0 < s), ENNReal.ofReal (Real.exp (2*s)-1) *
      pairAt d s Article.classicalD) = (d:ℝ≥0∞)+1 ∧
    (⨆ (s : ℝ) (_ : 0 < s), ENNReal.ofReal (Real.exp (2*s)-1) *
      pairAt d s (fun h _ => Article.TabaryD h)) = (d:ℝ≥0∞)+1 := by
  have h₁ (s : ℝ) (hs : 0 < s) :=
    pair_eq hd hs Article.classicalD (fun _ _ _ => rfl)
  have h₂ (s : ℝ) (hs : 0 < s) :=
    pair_eq hd hs (fun h _ => Article.TabaryD h) (fun _ _ hp => hp.tabary)
  refine ⟨fun s hs => ⟨h₁ s hs,h₂ s hs⟩,?_,?_⟩
  · rw [← exact_value hd]
    unfold allTimes
    exact iSup_congr fun s => iSup_congr fun hs => congrArg _ (h₁ s hs)
  rw [← exact_value hd]
  unfold allTimes
  exact iSup_congr fun s => iSup_congr fun hs => congrArg _ (h₂ s hs)

#print axioms pair_eq
#print axioms classical

end Optimal
end
end Landau.Sharp
