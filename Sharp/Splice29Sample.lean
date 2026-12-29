module
public import Sharp.Splice29Leaf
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
variable {w z : Word} {d : Data} {x : State q} {a r : ℝ}
def fill (v : Draw q) (u s t : Fin q) : Draw q :=
  Function.update (Function.update (Function.update v 4 u) 5 s) 6 t

theorem fill_four (v : Draw q) (u s t : Fin q) : fill v u s t 4 = u := by
  simp [fill]
theorem fill_five (v : Draw q) (u s t : Fin q) : fill v u s t 5 = s := by
  simp [fill]
theorem fill_six (v : Draw q) (u s t : Fin q) : fill v u s t 6 = t := by
  simp [fill]

theorem fill_low (v : Draw q) (u s t : Fin q) {i : Slot} (hi : i<4) :
    fill v u s t i = v i := by
  have h4 : i ≠ 4 := hi.ne
  have h5 : i ≠ 5 := (hi.trans (by decide : (4:Slot)<5)).ne
  have h6 : i ≠ 6 := (hi.trans (by decide : (4:Slot)<6)).ne
  simp [fill,h4,h5,h6]

theorem sample [NeZero q] (f : Draw q → ℝ) :
    (𝔼 v, f v) = 𝔼 v, 𝔼 u, 𝔼 s, 𝔼 t, f (fill v u s t) := by
  rw [refresh 6 f,refresh 5 (fun v => 𝔼 t, f (Function.update v 6 t))]
  exact refresh 4 (fun v => 𝔼 s, 𝔼 t, f (Function.update (Function.update v 5 s) 6 t))

def short : Leaf → Bool
  | .a | .F | .H => true
  | .G i | .J i | .R i | .U i => decide (i<4)
  | .C i j | .D i j => decide (i<4) && decide (j<4)

variable (v : Draw q) (u s t : Fin q) (a : ℝ) (x : State q)

theorem fill_val {p : Leaf} (hp : short p) :
    Leaf.value (fill v u s t) a x p = Leaf.value v a x p := by
  cases p <;> simp only [short, Bool.and_eq_true,decide_eq_true_eq] at hp <;> try rfl
  all_goals
    first | rw [Leaf.value,Leaf.value,fill_low _ _ _ _ hp]
          | rw [Leaf.value,Leaf.value,fill_low _ _ _ _ hp.1,fill_low _ _ _ _ hp.2]

theorem fill_read (hw : w.all short) : read (fill v u s t) a x w = read v a x w := by
  induction w with
  | nil => rfl
  | cons h w ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hw
    rw [cons_read,cons_read,fill_val _ _ _ _ _ _ ha,ih hb]

#print axioms fill_read

end Splice
end
end Landau.Sharp
