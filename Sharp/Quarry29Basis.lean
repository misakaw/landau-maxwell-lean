module
public import Sharp.Quarry29Trace
public import Sharp.Quarry29Slots
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Quarry

open Splice (Diagram book ID Leaf)
open Sill (State)
open scoped Matrix BigOperators
variable {q : ℕ} [NeZero q] (a : ℝ) (x : State q)

def MC (x : State q) : Mat q := Matrix.of x.C
def MD (x : State q) : Mat q := Matrix.of x.D

omit [NeZero q] in
theorem symmC (x : State q) : (MC x)ᵀ = MC x := by
  ext i j
  exact x.cSymm j i

omit [NeZero q] in
theorem symmD (x : State q) : (MD x)ᵀ = MD x := by
  ext i j
  exact x.dSymm j i

theorem cell0 : (book 0).eval a x = 1 := by
  change Diagram.eval ⟨0,[]⟩ a x = _
  simp [Diagram.eval,Splice.read]

theorem cell1 : (book 1).eval a x = (Sill.tr x.C) := by
  change Diagram.eval ⟨1,[.C 0 0]⟩ a x = _
  refine (slots1 (fun i0 => x.C i0 i0*1)).trans ?_
  simp only [mul_one,Sill.tr]

theorem cell2 : (book 2).eval a x = (Sill.tr x.D) := by
  change Diagram.eval ⟨1,[.D 0 0]⟩ a x = _
  refine (slots1 (fun i0 => x.D i0 i0*1)).trans ?_
  simp only [mul_one,Sill.tr]

theorem cell3 : (book 3).eval a x = ((Sill.tr x.C)*(Sill.tr x.C)) := by
  change Diagram.eval ⟨2,[.C 0 0,.C 1 1]⟩ a x = _
  refine (slots2 (fun i0 i1 => x.C i0 i0*(x.C i1 i1*1))).trans ?_
  simp only [mul_one,Sill.tr,Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem cell4 : (book 4).eval a x = ((Sill.tr x.C)*(Sill.tr x.D)) := by
  change Diagram.eval ⟨2,[.C 0 0,.D 1 1]⟩ a x = _
  refine (slots2 (fun i0 i1 => x.C i0 i0*(x.D i1 i1*1))).trans ?_
  simp only [mul_one,Sill.tr,Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem cell5 : (book 5).eval a x = ((Sill.tr x.D)*(Sill.tr x.D)) := by
  change Diagram.eval ⟨2,[.D 0 0,.D 1 1]⟩ a x = _
  refine (slots2 (fun i0 i1 => x.D i0 i0*(x.D i1 i1*1))).trans ?_
  simp only [mul_one,Sill.tr,Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem cell6 : (book 6).eval a x = ((Sill.tr x.C)*((Sill.tr x.C)*(Sill.tr x.C))) := by
  change Diagram.eval ⟨3,[.C 0 0,.C 1 1,.C 2 2]⟩ a x = _
  refine (slots3 (fun i0 i1 i2 => x.C i0 i0*(x.C i1 i1*(x.C i2 i2*1)))).trans ?_
  simp only [mul_one,Sill.tr,Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem cell7 : (book 7).eval a x = ((Sill.tr x.C)*((Sill.tr x.C)*(Sill.tr x.D))) := by
  change Diagram.eval ⟨3,[.C 0 0,.C 1 1,.D 2 2]⟩ a x = _
  refine (slots3 (fun i0 i1 i2 => x.C i0 i0*(x.C i1 i1*(x.D i2 i2*1)))).trans ?_
  simp only [mul_one,Sill.tr,Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem cell8 : (book 8).eval a x = ((Sill.tr x.C)*((Sill.tr x.D)*(Sill.tr x.D))) := by
  change Diagram.eval ⟨3,[.C 0 0,.D 1 1,.D 2 2]⟩ a x = _
  refine (slots3 (fun i0 i1 i2 => x.C i0 i0*(x.D i1 i1*(x.D i2 i2*1)))).trans ?_
  simp only [mul_one,Sill.tr,Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem cell9 : (book 9).eval a x = ((Sill.tr x.C)*((Sill.tr x.C)*((Sill.tr x.C)*(Sill.tr x.C)))) := by
  change Diagram.eval ⟨4,[.C 0 0,.C 1 1,.C 2 2,.C 3 3]⟩ a x = _
  refine (slots4 (fun i0 i1 i2 i3 => x.C i0 i0*(x.C i1 i1*(x.C i2 i2*(x.C i3 i3*1))))).trans ?_
  simp only [mul_one,Sill.tr,Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem cell10 : (book 10).eval a x = ((Sill.tr x.C)*((Sill.tr x.C)*((Sill.tr x.C)*(Sill.tr x.D)))) := by
  change Diagram.eval ⟨4,[.C 0 0,.C 1 1,.C 2 2,.D 3 3]⟩ a x = _
  refine (slots4 (fun i0 i1 i2 i3 => x.C i0 i0*(x.C i1 i1*(x.C i2 i2*(x.D i3 i3*1))))).trans ?_
  simp only [mul_one,Sill.tr,Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem cell11 : (book 11).eval a x = ((Sill.tr x.C)*((Sill.tr x.C)*((Sill.tr x.D)*(Sill.tr x.D)))) := by
  change Diagram.eval ⟨4,[.C 0 0,.C 1 1,.D 2 2,.D 3 3]⟩ a x = _
  refine (slots4 (fun i0 i1 i2 i3 => x.C i0 i0*(x.C i1 i1*(x.D i2 i2*(x.D i3 i3*1))))).trans ?_
  simp only [mul_one,Sill.tr,Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem cell12 : (book 12).eval a x = (x.R ⬝ᵥ x.R) := by
  change Diagram.eval ⟨1,[.R 0,.R 0]⟩ a x = _
  refine (slots1 (fun i0 => x.R i0*(x.R i0*1))).trans ?_
  simp only [mul_one,dotProduct]

theorem cell13 : (book 13).eval a x = (x.R ⬝ᵥ x.U) := by
  change Diagram.eval ⟨1,[.R 0,.U 0]⟩ a x = _
  refine (slots1 (fun i0 => x.R i0*(x.U i0*1))).trans ?_
  simp only [mul_one,dotProduct]

theorem cell14 : (book 14).eval a x = ((Sill.tr x.C)*(x.R ⬝ᵥ x.R)) := by
  change Diagram.eval ⟨2,[.C 0 0,.R 1,.R 1]⟩ a x = _
  refine (slots2 (fun i0 i1 => x.C i0 i0*(x.R i1*(x.R i1*1)))).trans ?_
  simp only [mul_one,Sill.tr,dotProduct,Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem cell15 : (book 15).eval a x = ((Sill.tr x.C)*(x.R ⬝ᵥ x.U)) := by
  change Diagram.eval ⟨2,[.C 0 0,.R 1,.U 1]⟩ a x = _
  refine (slots2 (fun i0 i1 => x.C i0 i0*(x.R i1*(x.U i1*1)))).trans ?_
  simp only [mul_one,Sill.tr,dotProduct,Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem cell16 : (book 16).eval a x = ((Sill.tr x.D)*(x.R ⬝ᵥ x.R)) := by
  change Diagram.eval ⟨2,[.D 0 0,.R 1,.R 1]⟩ a x = _
  refine (slots2 (fun i0 i1 => x.D i0 i0*(x.R i1*(x.R i1*1)))).trans ?_
  simp only [mul_one,Sill.tr,dotProduct,Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem cell17 : (book 17).eval a x = ((Sill.tr x.D)*(x.R ⬝ᵥ x.U)) := by
  change Diagram.eval ⟨2,[.D 0 0,.R 1,.U 1]⟩ a x = _
  refine (slots2 (fun i0 i1 => x.D i0 i0*(x.R i1*(x.U i1*1)))).trans ?_
  simp only [mul_one,Sill.tr,dotProduct,Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem cell18 : (book 18).eval a x = ((Sill.tr x.C)*((Sill.tr x.C)*(x.R ⬝ᵥ x.R))) := by
  change Diagram.eval ⟨3,[.C 0 0,.C 1 1,.R 2,.R 2]⟩ a x = _
  refine (slots3 (fun i0 i1 i2 => x.C i0 i0*(x.C i1 i1*(x.R i2*(x.R i2*1))))).trans ?_
  simp only [mul_one,Sill.tr,dotProduct,Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem cell19 : (book 19).eval a x = ((Sill.tr x.C)*((Sill.tr x.C)*(x.R ⬝ᵥ x.U))) := by
  change Diagram.eval ⟨3,[.C 0 0,.C 1 1,.R 2,.U 2]⟩ a x = _
  refine (slots3 (fun i0 i1 i2 => x.C i0 i0*(x.C i1 i1*(x.R i2*(x.U i2*1))))).trans ?_
  simp only [mul_one,Sill.tr,dotProduct,Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem cell20 : (book 20).eval a x = ((Sill.tr x.C)*((Sill.tr x.D)*(x.R ⬝ᵥ x.R))) := by
  change Diagram.eval ⟨3,[.C 0 0,.D 1 1,.R 2,.R 2]⟩ a x = _
  refine (slots3 (fun i0 i1 i2 => x.C i0 i0*(x.D i1 i1*(x.R i2*(x.R i2*1))))).trans ?_
  simp only [mul_one,Sill.tr,dotProduct,Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem cell21 : (book 21).eval a x = ((Sill.tr x.C)*((Sill.tr x.D)*(x.R ⬝ᵥ x.U))) := by
  change Diagram.eval ⟨3,[.C 0 0,.D 1 1,.R 2,.U 2]⟩ a x = _
  refine (slots3 (fun i0 i1 i2 => x.C i0 i0*(x.D i1 i1*(x.R i2*(x.U i2*1))))).trans ?_
  simp only [mul_one,Sill.tr,dotProduct,Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem cell22 : (book 22).eval a x = ((x.R ⬝ᵥ x.R)*(x.R ⬝ᵥ x.R)) := by
  change Diagram.eval ⟨2,[.R 0,.R 0,.R 1,.R 1]⟩ a x = _
  refine (slots2 (fun i0 i1 => x.R i0*(x.R i0*(x.R i1*(x.R i1*1))))).trans ?_
  simp only [mul_one,dotProduct,Finset.sum_mul]
  simp only [Finset.mul_sum,mul_assoc]

theorem cell23 : (book 23).eval a x = ((x.R ⬝ᵥ x.R)*(x.R ⬝ᵥ x.U)) := by
  change Diagram.eval ⟨2,[.R 0,.R 0,.R 1,.U 1]⟩ a x = _
  refine (slots2 (fun i0 i1 => x.R i0*(x.R i0*(x.R i1*(x.U i1*1))))).trans ?_
  simp only [mul_one,dotProduct,Finset.sum_mul]
  simp only [Finset.mul_sum,mul_assoc]

theorem cell24 : (book 24).eval a x = ((x.R ⬝ᵥ x.U)*(x.R ⬝ᵥ x.U)) := by
  change Diagram.eval ⟨2,[.R 0,.U 0,.R 1,.U 1]⟩ a x = _
  refine (slots2 (fun i0 i1 => x.R i0*(x.U i0*(x.R i1*(x.U i1*1))))).trans ?_
  simp only [mul_one,dotProduct,Finset.sum_mul]
  simp only [Finset.mul_sum,mul_assoc]

#print axioms cell24

end Quarry
end
end Landau.Sharp
