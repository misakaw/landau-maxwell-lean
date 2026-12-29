module
public import Sharp.Splice29Resolve
public import Sharp.Splice29Point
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

def joined (t : Factor) (s : List Link) :=
  t.word.map (Leaf.reindex (switches s ∘ (resolve t.links id).2))

def check (n : ℕ) (t : Factor) (m : Diagram) (e : ℕ) (s : List Link) : Bool :=
  decide (n + t.dim + e = m.count + t.inv + (resolve t.links id).1) &&
  decide (List.Perm ((joined t s).map Leaf.orient) (m.word.map Leaf.orient))

variable (a : ℝ) (x : State q)
theorem perm_read (v : Draw q) (w z : Word)
    (h : List.Perm (w.map Leaf.orient) (z.map Leaf.orient)) :
    read v a x w = read v a x z := by
  rw [← orient_read v a x w,← orient_read v a x z]
  exact (h.map (Leaf.value v a x)).prod_eq

theorem joined_avg (t : Factor) (s : List Link) :
    (𝔼 v : Draw q, read (v ∘ (resolve t.links id).2) a x t.word) =
      𝔼 v, read v a x (joined t s) := by
  simp only [joined,map_read]
  exact relabel (switches s) _ (fun v => read v a x t.word)

variable [NeZero q]
theorem factor_avg (t : Factor) (s : List Link) (d : Data) :
    (𝔼 v : Draw q, Factor.val v d a x t) =
      t.coeff q d*((q:ℝ)⁻¹^(resolve t.links id).1*(𝔼 v, read v a x (joined t s))) := by
  simp only [Factor.val,← Finset.mul_expect]
  rw [← joined_avg]
  exact congrArg _ (resolve_avg t.links id (fun v => read v a x t.word))

theorem power_flip (u b e n : ℕ) (h : n+e=u+b) :
    (q:ℝ)^n*(q:ℝ)⁻¹^b = (q:ℝ)^u*(q:ℝ)⁻¹^e := by
  rw [inv_pow,inv_pow,← div_eq_mul_inv,← div_eq_mul_inv,
    div_eq_div_iff (pow_ne_zero b (Nat.cast_ne_zero.mpr (NeZero.ne q)))
      (pow_ne_zero e (Nat.cast_ne_zero.mpr (NeZero.ne q))),← pow_add,← pow_add,h]

theorem contract {n : ℕ} {t : Factor} {m : Diagram} {e : ℕ} {s : List Link}
    (h : check n t m e s) (d : Data) :
    (q:ℝ)^n*(𝔼 v : Draw q, Factor.val v d a x t) =
      (t.sign:ℝ)*(q:ℝ)⁻¹^e*(t.letters.map (letter d)).prod*m.eval a x := by
  obtain ⟨hp,hw⟩ := Bool.and_eq_true_iff.mp h
  have hk := power_flip (q:=q) m.count (t.inv+(resolve t.links id).1) e (n+t.dim)
    ((of_decide_eq_true hp).trans (Nat.add_assoc _ _ _))
  rw [pow_add,pow_add] at hk
  rw [factor_avg a x t s d]
  simp_rw [fun v => perm_read a x v (joined t s) m.word (of_decide_eq_true hw)]
  unfold Factor.coeff Diagram.eval
  linear_combination (t.sign:ℝ)*(t.letters.map (letter d)).prod*
    (𝔼 v, read v a x m.word)*hk

#print axioms contract

end Splice
end
end Landau.Sharp
