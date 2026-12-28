module
public import Sharp.Charge28Cloud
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

namespace Prompt
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ : ℝ}

variable {m : ℕ}

def boundary (t : ℝ) := 9/10*Axial.timeX t-11*(Axial.timeX t)^2

def inside (t δ : ℝ) : Prop :=
  Axial.timeX t < 1/16 ∧ (Axial.timeX t)^3 < δ ∧ δ < boundary t

theorem escape : ¬ inside t δ ↔ Digits.D3.Safe (Axial.timeX t) δ := by
  simp only [inside,boundary,Digits.D3.Safe,not_and,not_lt]
  grind

theorem ceiling (t : ℝ) : boundary t ≤ 81/4400 := by
  unfold boundary
  nlinarith only [sq_nonneg (220*Axial.timeX t-9)]

theorem time_cut (t : ℝ) : 1/16 ≤ Axial.timeX t ↔ Real.log (16/15) ≤ t := by
  rw [Real.log_le_iff_le_exp (by norm_num),Axial.timeX,Real.exp_neg,le_sub_comm,
    inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  constructor <;> intro h <;> linarith only [h]

def Lens (m : ℕ) (a b : ℝ) : Set (Peak.Point m 3 × ℝ) :=
  {p | Peak.Valid p.1 ∧ p.2 ∈ Icc a Three.gate ∧ Axial.timeX p.2 ≤ 1/16 ∧
    (∀ i, max b ((Axial.timeX p.2)^3) ≤ Thin.delta p.1 i) ∧
    ∃ j, Thin.delta p.1 j ≤ boundary p.2}

theorem lens_compact (m : ℕ) (a b : ℝ) : IsCompact (Lens m a b) := by
  let F (i : Fin 3) : Peak.Point m 3 × ℝ → ℝ := fun p => Thin.delta p.1 i
  let X : Peak.Point m 3 × ℝ → ℝ := fun p => Axial.timeX p.2
  have hf (i : Fin 3) : Continuous (F i) := (Thin.delta_cont i).comp continuous_fst
  have hx : Continuous X := by unfold X Axial.timeX;fun_prop
  have hu : Continuous boundary := by unfold boundary Axial.timeX;fun_prop
  have hL : IsClosed {p | ∀ i, max b ((X p)^3) ≤ F i p} := by
    rw [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (continuous_const.max (hx.pow 3)) (hf i)
  have hU : IsClosed {p | ∃ i, F i p ≤ boundary p.2} := by
    rw [ofPred_exists]
    exact isClosed_iUnion_of_finite fun i => isClosed_le (hf i) (hu.comp continuous_snd)
  have hV := (Peak.valid_compact m 3).prod (isCompact_Icc (a := a) (b := Three.gate))
  have he : Lens m a b =
      ({x | Peak.Valid x} ×ˢ Icc a Three.gate) ∩
      ({p | X p ≤ 1/16} ∩ {p | ∀ i, max b ((X p)^3) ≤ F i p} ∩
        {p | ∃ i, F i p ≤ boundary p.2}) := by
    ext p
    simp only [Lens,mem_ofPred_eq,mem_inter_iff,mem_prod,F,X,and_assoc]
  rw [he]
  exact hV.inter_right (((isClosed_le hx continuous_const).inter hL).inter hU)

/-- Include the value 4 so that even an empty remaining band is harmless. -/
def scores (a b : ℝ) : Set ℝ :=
  insert 4 (⋃ m : Fin 11, (fun p : Peak.Point m.val 3 × ℝ => Peak.value p.1 p.2) ''
    Lens m.val a b)

theorem compact_scores (ha : 0 < a) (b : ℝ) :
    IsCompact (scores a b) := by
  apply IsCompact.insert
  apply isCompact_iUnion
  intro m
  refine (lens_compact m.val a b).image_of_continuousOn
    ((Peak.continuous_value Early.h3 m.val).mono ?_)
  intro p hp
  exact ⟨hp.1,ha.trans_le hp.2.1.1⟩

theorem mem_scores {x : Peak.Point m 3} (hm : m ≤ 10) (h : (x,t) ∈ Lens m a b) :
    Peak.value x t ∈ scores a b :=
  Or.inr (mem_iUnion.mpr ⟨⟨m,by omega⟩,⟨(x,t),h,rfl⟩⟩)

theorem scores_upper (ha : 0 < a) (h : r ∈ scores a b) :
    r ≤ Twin.bestConstant 3 := by
  rcases h with rfl|hh
  · have hh := (Twin.proposition_eight Early.h3).1
    norm_num at hh
    exact hh
  obtain ⟨_,p,hp,rfl⟩ := mem_iUnion.mp hh
  exact Peak.value_le Early.h3 (Peak.approachable_of_valid hp.1) (ha.trans_le hp.2.1.1)

#print axioms compact_scores
#print axioms scores_upper
#print axioms time_cut

end Prompt

end Dual

end
end Landau.Sharp
