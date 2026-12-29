module
public import Sharp.Quarry29Basis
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

theorem cell25 : (book 25).eval a x = (x.R ⬝ᵥ MC x *ᵥ x.R) := by
  change Diagram.eval ⟨2,[.R 0,.C 0 1,.R 1]⟩ a x = _
  refine (slots2 (fun i0 i1 => x.R i0*(x.C i0 i1*(x.R i1*1)))).trans ?_
  simp only [mul_one,Matrix.mulVec,dotProduct,MC,Matrix.of_apply,Finset.mul_sum]

theorem cell26 : (book 26).eval a x = (x.R ⬝ᵥ MC x *ᵥ x.U) := by
  change Diagram.eval ⟨2,[.R 0,.C 0 1,.U 1]⟩ a x = _
  refine (slots2 (fun i0 i1 => x.R i0*(x.C i0 i1*(x.U i1*1)))).trans ?_
  simp only [mul_one,Matrix.mulVec,dotProduct,MC,Matrix.of_apply,Finset.mul_sum]

theorem cell27 : (book 27).eval a x = (x.U ⬝ᵥ x.U) := by
  change Diagram.eval ⟨1,[.U 0,.U 0]⟩ a x = _
  refine (slots1 (fun i0 => x.U i0*(x.U i0*1))).trans ?_
  simp only [mul_one,dotProduct]

theorem cell28 : (book 28).eval a x = (x.U ⬝ᵥ MC x *ᵥ x.U) := by
  change Diagram.eval ⟨2,[.U 0,.C 0 1,.U 1]⟩ a x = _
  refine (slots2 (fun i0 i1 => x.U i0*(x.C i0 i1*(x.U i1*1)))).trans ?_
  simp only [mul_one,Matrix.mulVec,dotProduct,MC,Matrix.of_apply,Finset.mul_sum]

theorem cell29 : (book 29).eval a x = ((Sill.tr x.C)*(x.R ⬝ᵥ MC x *ᵥ x.R)) := by
  change Diagram.eval ⟨3,[.C 0 0,.R 1,.C 1 2,.R 2]⟩ a x = _
  refine (slots3 (fun i0 i1 i2 => x.C i0 i0*(x.R i1*(x.C i1 i2*(x.R i2*1))))).trans ?_
  simp only [mul_one,Sill.tr,Matrix.mulVec,dotProduct,MC,Matrix.of_apply,Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem cell30 : (book 30).eval a x = ((Sill.tr x.C)*(x.R ⬝ᵥ MC x *ᵥ x.U)) := by
  change Diagram.eval ⟨3,[.C 0 0,.R 1,.C 1 2,.U 2]⟩ a x = _
  refine (slots3 (fun i0 i1 i2 => x.C i0 i0*(x.R i1*(x.C i1 i2*(x.U i2*1))))).trans ?_
  simp only [mul_one,Sill.tr,Matrix.mulVec,dotProduct,MC,Matrix.of_apply,Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem cell31 : (book 31).eval a x = ((Sill.tr x.C)*(x.U ⬝ᵥ x.U)) := by
  change Diagram.eval ⟨2,[.C 0 0,.U 1,.U 1]⟩ a x = _
  refine (slots2 (fun i0 i1 => x.C i0 i0*(x.U i1*(x.U i1*1)))).trans ?_
  simp only [mul_one,Sill.tr,dotProduct,Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem cell32 : (book 32).eval a x = ((Sill.tr x.C)*(x.U ⬝ᵥ MC x *ᵥ x.U)) := by
  change Diagram.eval ⟨3,[.C 0 0,.U 1,.C 1 2,.U 2]⟩ a x = _
  refine (slots3 (fun i0 i1 i2 => x.C i0 i0*(x.U i1*(x.C i1 i2*(x.U i2*1))))).trans ?_
  simp only [mul_one,Sill.tr,Matrix.mulVec,dotProduct,MC,Matrix.of_apply,Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem cell33 : (book 33).eval a x = (x.R ⬝ᵥ MD x *ᵥ x.R) := by
  change Diagram.eval ⟨2,[.R 0,.D 0 1,.R 1]⟩ a x = _
  refine (slots2 (fun i0 i1 => x.R i0*(x.D i0 i1*(x.R i1*1)))).trans ?_
  simp only [mul_one,Matrix.mulVec,dotProduct,MD,Matrix.of_apply,Finset.mul_sum]

theorem cell34 : (book 34).eval a x = ((Sill.tr x.C)*(x.R ⬝ᵥ MD x *ᵥ x.R)) := by
  change Diagram.eval ⟨3,[.C 0 0,.R 1,.D 1 2,.R 2]⟩ a x = _
  refine (slots3 (fun i0 i1 i2 => x.C i0 i0*(x.R i1*(x.D i1 i2*(x.R i2*1))))).trans ?_
  simp only [mul_one,Sill.tr,Matrix.mulVec,dotProduct,MD,Matrix.of_apply,Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem cell35 : (book 35).eval a x = ((Sill.tr x.D)*(x.R ⬝ᵥ MC x *ᵥ x.R)) := by
  change Diagram.eval ⟨3,[.D 0 0,.R 1,.C 1 2,.R 2]⟩ a x = _
  refine (slots3 (fun i0 i1 i2 => x.D i0 i0*(x.R i1*(x.C i1 i2*(x.R i2*1))))).trans ?_
  simp only [mul_one,Sill.tr,Matrix.mulVec,dotProduct,MC,Matrix.of_apply,Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem cell36 : (book 36).eval a x = ((Sill.tr x.D)*(x.R ⬝ᵥ MD x *ᵥ x.R)) := by
  change Diagram.eval ⟨3,[.D 0 0,.R 1,.D 1 2,.R 2]⟩ a x = _
  refine (slots3 (fun i0 i1 i2 => x.D i0 i0*(x.R i1*(x.D i1 i2*(x.R i2*1))))).trans ?_
  simp only [mul_one,Sill.tr,Matrix.mulVec,dotProduct,MD,Matrix.of_apply,Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem cell37 : (book 37).eval a x = (x.R ⬝ᵥ (MC x*MC x) *ᵥ x.R) := by
  change Diagram.eval ⟨3,[.R 0,.C 0 1,.C 1 2,.R 2]⟩ a x = _
  rw [← Matrix.mulVec_mulVec]
  refine (slots3 (fun i0 i1 i2 => x.R i0*(x.C i0 i1*(x.C i1 i2*(x.R i2*1))))).trans ?_
  simp only [mul_one,Matrix.mulVec,dotProduct,MC,Matrix.of_apply,Finset.mul_sum]

theorem cell38 : (book 38).eval a x = (x.R ⬝ᵥ (MC x*MD x) *ᵥ x.R) := by
  change Diagram.eval ⟨3,[.R 0,.C 0 1,.D 1 2,.R 2]⟩ a x = _
  rw [← Matrix.mulVec_mulVec]
  refine (slots3 (fun i0 i1 i2 => x.R i0*(x.C i0 i1*(x.D i1 i2*(x.R i2*1))))).trans ?_
  simp only [mul_one,Matrix.mulVec,dotProduct,MC,MD,Matrix.of_apply,Finset.mul_sum]

theorem cell39 : (book 39).eval a x = (x.R ⬝ᵥ (MC x*MC x) *ᵥ x.U) := by
  change Diagram.eval ⟨3,[.R 0,.C 0 1,.C 1 2,.U 2]⟩ a x = _
  rw [← Matrix.mulVec_mulVec]
  refine (slots3 (fun i0 i1 i2 => x.R i0*(x.C i0 i1*(x.C i1 i2*(x.U i2*1))))).trans ?_
  simp only [mul_one,Matrix.mulVec,dotProduct,MC,Matrix.of_apply,Finset.mul_sum]

theorem cell40 : (book 40).eval a x = (x.R ⬝ᵥ MD x *ᵥ x.U) := by
  change Diagram.eval ⟨2,[.R 0,.D 0 1,.U 1]⟩ a x = _
  refine (slots2 (fun i0 i1 => x.R i0*(x.D i0 i1*(x.U i1*1)))).trans ?_
  simp only [mul_one,Matrix.mulVec,dotProduct,MD,Matrix.of_apply,Finset.mul_sum]

theorem cell41 : (book 41).eval a x = (x.R ⬝ᵥ (MD x*MC x) *ᵥ x.U) := by
  change Diagram.eval ⟨3,[.R 0,.D 0 1,.C 1 2,.U 2]⟩ a x = _
  rw [← Matrix.mulVec_mulVec]
  refine (slots3 (fun i0 i1 i2 => x.R i0*(x.D i0 i1*(x.C i1 i2*(x.U i2*1))))).trans ?_
  simp only [mul_one,Matrix.mulVec,dotProduct,MC,MD,Matrix.of_apply,Finset.mul_sum]

theorem cell42 : (book 42).eval a x = (Matrix.trace (MC x*MC x)) := by
  change Diagram.eval ⟨2,[.C 0 1,.C 1 0]⟩ a x = _
  refine (slots2 (fun i0 i1 => x.C i0 i1*(x.C i1 i0*1))).trans ?_
  simp only [mul_one,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,MC,Matrix.of_apply]

theorem cell43 : (book 43).eval a x = (Matrix.trace (MC x*MD x)) := by
  change Diagram.eval ⟨2,[.C 0 1,.D 1 0]⟩ a x = _
  refine (slots2 (fun i0 i1 => x.C i0 i1*(x.D i1 i0*1))).trans ?_
  simp only [mul_one,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,MC,MD,Matrix.of_apply]

theorem cell44 : (book 44).eval a x = (Matrix.trace (MC x*(MC x*MC x))) := by
  change Diagram.eval ⟨3,[.C 0 1,.C 1 2,.C 2 0]⟩ a x = _
  refine (slots3 (fun i0 i1 i2 => x.C i0 i1*(x.C i1 i2*(x.C i2 i0*1)))).trans ?_
  simp only [mul_one,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,MC,Matrix.of_apply,Finset.mul_sum]

theorem cell45 : (book 45).eval a x = (Matrix.trace (MC x*(MC x*MD x))) := by
  change Diagram.eval ⟨3,[.C 0 1,.C 1 2,.D 2 0]⟩ a x = _
  refine (slots3 (fun i0 i1 i2 => x.C i0 i1*(x.C i1 i2*(x.D i2 i0*1)))).trans ?_
  simp only [mul_one,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,MC,MD,Matrix.of_apply,Finset.mul_sum]

theorem cell46 : (book 46).eval a x = (Matrix.trace (MD x*MD x)) := by
  change Diagram.eval ⟨2,[.D 0 1,.D 1 0]⟩ a x = _
  refine (slots2 (fun i0 i1 => x.D i0 i1*(x.D i1 i0*1))).trans ?_
  simp only [mul_one,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,MD,Matrix.of_apply]

theorem cell47 : (book 47).eval a x = (Matrix.trace (MC x*(MD x*MD x))) := by
  change Diagram.eval ⟨3,[.C 0 1,.D 1 2,.D 2 0]⟩ a x = _
  refine (slots3 (fun i0 i1 i2 => x.C i0 i1*(x.D i1 i2*(x.D i2 i0*1)))).trans ?_
  simp only [mul_one,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,MC,MD,Matrix.of_apply,Finset.mul_sum]

theorem cell48 : (book 48).eval a x = (Matrix.trace (MC x*(MC x*(MC x*MC x)))) := by
  change Diagram.eval ⟨4,[.C 0 1,.C 1 2,.C 2 3,.C 3 0]⟩ a x = _
  refine (slots4 (fun i0 i1 i2 i3 => x.C i0 i1*(x.C i1 i2*(x.C i2 i3*(x.C i3 i0*1))))).trans ?_
  simp only [mul_one,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,MC,Matrix.of_apply,Finset.mul_sum]

theorem cell49 : (book 49).eval a x = (Matrix.trace (MC x*(MC x*(MC x*MD x)))) := by
  change Diagram.eval ⟨4,[.C 0 1,.C 1 2,.C 2 3,.D 3 0]⟩ a x = _
  refine (slots4 (fun i0 i1 i2 i3 => x.C i0 i1*(x.C i1 i2*(x.C i2 i3*(x.D i3 i0*1))))).trans ?_
  simp only [mul_one,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,MC,MD,Matrix.of_apply,Finset.mul_sum]

theorem cell50 : (book 50).eval a x = (Matrix.trace (MC x*(MD x*(MC x*MD x)))) := by
  change Diagram.eval ⟨4,[.C 0 1,.D 1 2,.C 2 3,.D 3 0]⟩ a x = _
  refine (slots4 (fun i0 i1 i2 i3 => x.C i0 i1*(x.D i1 i2*(x.C i2 i3*(x.D i3 i0*1))))).trans ?_
  simp only [mul_one,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,MC,MD,Matrix.of_apply,Finset.mul_sum]

#print axioms cell50

end Quarry
end
end Landau.Sharp
