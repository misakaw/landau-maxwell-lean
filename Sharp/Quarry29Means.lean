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

theorem cell51 : (book 51).eval a x = (x.H*x.H) := by
  change Diagram.eval ⟨0,[.H,.H]⟩ a x = _
  simp [Diagram.eval,Splice.read,Leaf.value]

theorem cell52 : (book 52).eval a x = (x.F*x.H) := by
  change Diagram.eval ⟨0,[.F,.H]⟩ a x = _
  simp [Diagram.eval,Splice.read,Leaf.value]

theorem cell53 : (book 53).eval a x = (x.F*x.F) := by
  change Diagram.eval ⟨0,[.F,.F]⟩ a x = _
  simp [Diagram.eval,Splice.read,Leaf.value]

theorem cell54 : (book 54).eval a x = ((Sill.tr x.C)*(x.H*x.H)) := by
  change Diagram.eval ⟨1,[.C 0 0,.H,.H]⟩ a x = _
  refine (slots1 (fun i0 => x.C i0 i0*(x.H*(x.H*1)))).trans ?_
  simp only [mul_one,Sill.tr,Finset.sum_mul]

theorem cell55 : (book 55).eval a x = ((Sill.tr x.C)*(x.F*x.H)) := by
  change Diagram.eval ⟨1,[.C 0 0,.F,.H]⟩ a x = _
  refine (slots1 (fun i0 => x.C i0 i0*(x.F*(x.H*1)))).trans ?_
  simp only [mul_one,Sill.tr,Finset.sum_mul]

theorem cell56 : (book 56).eval a x = ((Sill.tr x.C)*(x.F*x.F)) := by
  change Diagram.eval ⟨1,[.C 0 0,.F,.F]⟩ a x = _
  refine (slots1 (fun i0 => x.C i0 i0*(x.F*(x.F*1)))).trans ?_
  simp only [mul_one,Sill.tr,Finset.sum_mul]

theorem cell57 : (book 57).eval a x = ((x.J ⬝ᵥ x.R)*x.H) := by
  change Diagram.eval ⟨1,[.J 0,.R 0,.H]⟩ a x = _
  refine (slots1 (fun i0 => x.J i0*(x.R i0*(x.H*1)))).trans ?_
  simp only [mul_one,dotProduct,Finset.sum_mul,mul_assoc]

theorem cell58 : (book 58).eval a x = ((x.J ⬝ᵥ x.R)*x.F) := by
  change Diagram.eval ⟨1,[.J 0,.R 0,.F]⟩ a x = _
  refine (slots1 (fun i0 => x.J i0*(x.R i0*(x.F*1)))).trans ?_
  simp only [mul_one,dotProduct,Finset.sum_mul,mul_assoc]

theorem cell59 : (book 59).eval a x = (x.J ⬝ᵥ x.J) := by
  change Diagram.eval ⟨1,[.J 0,.J 0]⟩ a x = _
  refine (slots1 (fun i0 => x.J i0*(x.J i0*1))).trans ?_
  simp only [mul_one,dotProduct]

theorem cell60 : (book 60).eval a x = (x.J ⬝ᵥ MC x *ᵥ x.J) := by
  change Diagram.eval ⟨2,[.J 0,.C 0 1,.J 1]⟩ a x = _
  refine (slots2 (fun i0 i1 => x.J i0*(x.C i0 i1*(x.J i1*1)))).trans ?_
  simp only [mul_one,Matrix.mulVec,dotProduct,MC,Matrix.of_apply,Finset.mul_sum]

#print axioms cell60

end Quarry
end
end Landau.Sharp
