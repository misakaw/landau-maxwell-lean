module
public import Sharp.Early28Finite
public import Sharp.ThinRelax28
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

namespace Early
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T : ℝ}

variable {m : ℕ} {g : ℝ → ℝ}

def Band (m : ℕ) (a b : ℝ) (g : ℝ → ℝ) : Set (Peak.Point m 3 × ℝ) :=
  {p | Peak.Valid p.1 ∧ p.2 ∈ Icc a Three.gate ∧
    (∀ i, b ≤ Thin.delta p.1 i) ∧ ∃ k, Thin.delta p.1 k ≤ g p.2}

theorem band_compact (m : ℕ) (a b : ℝ) (hc : Continuous g) :
    IsCompact (Band m a b g) := by
  let F (i : Fin 3) : Peak.Point m 3 × ℝ → ℝ := fun p => Thin.delta p.1 i
  have hf (i : Fin 3) : Continuous (F i) := (Thin.delta_cont i).comp continuous_fst
  have hL : IsClosed {p | ∀ i, b ≤ F i p} := by
    rw [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (hf i)
  have hU : IsClosed {p | ∃ k, F k p ≤ g p.2} := by
    rw [ofPred_exists]
    exact isClosed_iUnion_of_finite fun k => isClosed_le (hf k) (hc.comp continuous_snd)
  have hV := (Peak.valid_compact m 3).prod (isCompact_Icc (a := a) (b := Three.gate))
  have he : Band m a b g =
      ({x | Peak.Valid x} ×ˢ Icc a Three.gate) ∩
      ({p | ∀ i, b ≤ F i p} ∩ {p | ∃ k, F k p ≤ g p.2}) := by
    ext p
    simp only [Band,mem_ofPred_eq,mem_inter_iff,mem_prod,F,and_assoc]
  rw [he]
  exact hV.inter_right (hL.inter hU)

/-- Include the value 4 so that even an empty remaining band is harmless. -/
def scores (a b : ℝ) (g : ℝ → ℝ) : Set ℝ :=
  insert 4 (⋃ m : Fin 11, (fun p : Peak.Point m.val 3 × ℝ => Peak.value p.1 p.2) ''
    Band m.val a b g)

theorem compact_scores (ha : 0 < a) (b : ℝ) (hc : Continuous g) :
    IsCompact (scores a b g) := by
  apply IsCompact.insert
  apply isCompact_iUnion
  intro m
  refine (band_compact m.val a b hc).image_of_continuousOn
    ((Peak.continuous_value h3 m.val).mono ?_)
  intro p hp
  exact ⟨hp.1,ha.trans_le hp.2.1.1⟩

theorem mem_scores {x : Peak.Point m 3} (hm : m ≤ 10) (h : (x,t) ∈ Band m a b g) :
    Peak.value x t ∈ scores a b g :=
  Or.inr (mem_iUnion.mpr ⟨⟨m,by omega⟩,⟨(x,t),h,rfl⟩⟩)

theorem scores_upper (ha : 0 < a) (h : r ∈ scores a b g) :
    r ≤ Twin.bestConstant 3 := by
  rcases h with rfl|hh
  · have hh := (Twin.proposition_eight h3).1
    norm_num at hh
    exact hh
  obtain ⟨_,p,hp,rfl⟩ := mem_iUnion.mp hh
  exact Peak.value_le h3 (Peak.approachable_of_valid hp.1) (ha.trans_le hp.2.1.1)

#print axioms compact_scores
#print axioms scores_upper

end Early

end Dual

end
end Landau.Sharp
