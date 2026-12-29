module
public import Sharp.Splice29Book
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Splice

open Sill (State Data Coord view step drive drift gap slope diag edge gust wind)
open LatticeFlow (Bounded Coeff Motion Expansion Generates)
open scoped BigOperators
variable {q : ℕ}

def awake : Leaf → Bool
  | .a | .G _ => true
  | _ => false

theorem leaf_start {h : Leaf} (hh : awake h = false) (v : Draw q) (a : ℝ) (g : Fin q → ℝ) :
    Leaf.value v a (Sill.start g) h = 0 := by
  cases h <;> simp_all [awake,Sill.start,Leaf.value]

theorem word_start {w : Word} (hw : w.all awake = false)
    (v : Draw q) (a : ℝ) (g : Fin q → ℝ) : read v a (Sill.start g) w = 0 := by
  induction w with
  | nil => simp at hw
  | cons h w ih =>
    by_cases hh : awake h = false
    · rw [cons_read,leaf_start hh,zero_mul]
    have he : awake h = true := Bool.eq_true_of_not_eq_false hh
    rw [cons_read,ih (by simpa only [List.all_cons,he,Bool.true_and] using hw),mul_zero]

theorem start_cases : ∀ i : ID, i = 0 ∨ i = 85 ∨ i = 101 ∨ (book i).word.all awake = false := by
  decide +kernel

variable [NeZero q]
def seed (a : ℝ) (g : Fin q → ℝ) (i : ID) :=
  if i = 0 then (1:ℝ) else if i = 85 then ∑ j, g j * g j else if i = 101 then a*a else 0

theorem one_slot (f : Fin q → ℝ) :
    (q:ℝ)*(𝔼 v : Draw q, f (v 0)) = ∑ j, f j := by
  have hq : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  rw [refresh 0 (fun v : Draw q => f (v 0))]
  simp only [Function.update_self,Fintype.expect_const]
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,mul_div_cancel₀ _ hq]

theorem book_start (a : ℝ) (g : Fin q → ℝ) (i : ID) :
    (book i).eval a (Sill.start g) = seed a g i := by
  by_cases he : i = 0
  · subst i
    change Diagram.eval ⟨0,[]⟩ _ _ = _
    simp [Diagram.eval,read,seed]
  by_cases hg : i = 85
  · subst i
    change Diagram.eval ⟨1,[.G 0,.G 0]⟩ _ _ = _
    simp only [seed,ite_eq_right he,↓reduceIte,Diagram.eval,cons_read,nil_read,Leaf.value,Sill.start,pow_one,mul_one]
    exact one_slot (fun j => g j*g j)
  by_cases ha : i = 101
  · subst i
    change Diagram.eval ⟨0,[.a,.a]⟩ _ _ = _
    simp [Diagram.eval,read,seed,Leaf.value]
  have hw := ((start_cases i).resolve_left he).resolve_left hg |>.resolve_left ha
  simp only [Diagram.eval,word_start hw,seed,ite_eq_right he,ite_eq_right hg,ite_eq_right ha,Fintype.expect_const,
    mul_zero]

#print axioms book_start

end Splice
end
end Landau.Sharp
