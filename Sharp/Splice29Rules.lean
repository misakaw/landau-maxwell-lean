module
public import Sharp.Splice29Forces
public import Sharp.Splice29Point
public import Sharp.Splice29Sample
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

variable (d : Data) (a : ℝ) (x : State q) (v : Draw q) (u s t : Fin q)

def mixed (b e : Data) (a : ℝ) (x : State q) (v : Draw q) (u : Fin q) : Word → ℝ
  | [] => 0
  | h::w => Leaf.value v 0 (wind b x) h * read v a x w +
      Leaf.value v 0 (gust b a x u) h * rise e a x v u w +
      Leaf.value v a x h * mixed b e a x v u w

theorem rise_avg [NeZero q] (w : Word) :
    (𝔼 z, rise (marked d x z) a x v u w) = rise d a x v u w := by
  induction w with
  | nil => exact Fintype.expect_const _
  | cons h w ih =>
    simp only [rise,Finset.expect_add_distrib,← Finset.mul_expect,← Finset.expect_mul,first_avg,ih]

theorem mixed_avg [NeZero q] (w : Word) :
    (𝔼 s, 𝔼 t, mixed (marked d x s) (marked d x t) a x v u w) = push d a x v u w := by
  induction w with
  | nil => simp only [mixed,push,Fintype.expect_const]
  | cons h w ih =>
    simp only [mixed,push,Finset.expect_add_distrib,Fintype.expect_const,← Finset.mul_expect,
      ← Finset.expect_mul,first_avg,second_avg,rise_avg,ih]

theorem read_once (hw : w.all short) :
    total (fill v u s t) d a x (once w) = rise (marked d x t) a x v u w := by
  induction w with
  | nil => rfl
  | cons h w ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hw
    simp only [once,append_total,cross_total,whole_total,force_val,fill_four,fill_six,
      fill_val _ _ _ _ _ _ ha,fill_read _ _ _ _ _ _ hb,ih hb,cons_read,nil_read,
      mul_one,rise]

theorem read_twice (hw : w.all short) :
    total (fill v u s t) d a x (twiceAt w) = mixed (marked d x s) (marked d x t) a x v u w := by
  induction w with
  | nil => rfl
  | cons h w ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hw
    simp only [twiceAt,append_total,cross_total,whole_total,force_val,bend_val,fill_four,
      fill_five,fill_val _ _ _ _ _ _ ha,fill_read _ _ _ _ _ _ hb,ih hb,cons_read,nil_read,
      mul_one,read_once d a x v u s t hb,mixed]

theorem total_avg [NeZero q] (hw : w.all short) :
    (𝔼 v, total v d a x (twiceAt w)) = 𝔼 v, 𝔼 u, push d a x v u w := by
  rw [sample]
  simp_rw [fun v u s t => read_twice d a x v u s t hw,mixed_avg]

#print axioms total_avg

end Splice
end
end Landau.Sharp
