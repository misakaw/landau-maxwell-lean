module
public import Sharp.Hinge29Heat
public import Sharp.Keel29Chord
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Hinge
variable {d : ℕ}

open Flex (Mat)
open Rim (Orth orbit)
open Matrix (vecMulVec)
open Roll (blade turn unit)
open scoped Matrix
variable {A B O Q : Mat d} {x u z : Space d} {i j k : Fin d}
    {a b c t h s r α : ℝ}
theorem carry_sub (O A B : Mat d) :
    carry O (A-B) = carry O A - carry O B := by
  rw [carry,carry,carry,mul_sub,sub_mul]

theorem carry_smul (O A : Mat d) (r : ℝ) :
    carry O (r • A) = r • carry O A := by
  rw [carry,carry,Matrix.mul_smul,Matrix.smul_mul]

theorem Fixed.identity (ho : Fixed k O) : carry O 1 = 1 := by
  rw [carry,mul_one]
  exact ho.orth

theorem Fixed.product (ho : Fixed k O) (A B : Mat d) :
    carry O A * carry O B = carry O (A*B) := by
  rw [carry,carry,carry,mul_assoc,← mul_assoc Oᵀ,← mul_assoc Oᵀ,
    ho.orth.reverse,one_mul]
  simp only [mul_assoc]

theorem Fixed.apply (ho : Fixed k O) (A : Mat d) (x : Space d) :
    carry O A *ᵥ (O *ᵥ x) = O *ᵥ (A *ᵥ x) := by
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,carry,mul_assoc,
    ho.orth.reverse,mul_one]

theorem Fixed.cost (ho : Fixed k O) (A : Mat d) (x : Space d) :
    Keel.sq (carry O A) (O *ᵥ x) = Keel.sq A x := by
  rw [Keel.sq,Keel.sq,ho.apply]
  exact ho.dot _ _

theorem Fixed.trace (ho : Fixed k O) (A : Mat d) :
    Matrix.trace (carry O A) = Matrix.trace A := Stage.trace_rotate ho.orth.reverse _

theorem Fixed.price (ho : Fixed k O) (A B : Mat d) :
    Matrix.trace (carry O B * carry O A * carry O B * carry O A) =
      Matrix.trace (B*A*B*A) := by
  rw [ho.product,ho.product,ho.product,ho.trace]

theorem Fixed.secant (ho : Fixed k O) (l u : ℝ) (V : Mat d) :
    Keel.secant l u (carry O V) = carry O (Keel.secant l u V) := by
  rw [Keel.secant,Keel.secant,carry_smul,carry_sub,carry_smul,ho.identity]

def adjusted (k : Fin d) (a b : ℝ) (x u : Space d) :=
  u - diag k a b *ᵥ x

def corrected (k : Fin d) (a b : ℝ) (Q B : Mat d) :=
  B - (diag k a b * Q + Q * diag k a b)

theorem Fixed.adjusted (ho : Fixed k O) (a b : ℝ) (x u : Space d) :
    Hinge.adjusted k a b (O *ᵥ x) (O *ᵥ u) = O *ᵥ Hinge.adjusted k a b x u := by
  rw [Hinge.adjusted,Hinge.adjusted,Matrix.mulVec_sub,Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec,ho.diag_comm]

theorem Fixed.corrected (ho : Fixed k O) (a b : ℝ) (Q B : Mat d) :
    Hinge.corrected k a b (carry O Q) (carry O B) = carry O (Hinge.corrected k a b Q B) := by
  rw [Hinge.corrected,Hinge.corrected,carry_sub,carry_add,← ho.product,← ho.product,
    ho.carry_diag]

theorem corrected_entry (k : Fin d) (a b : ℝ) (Q B : Mat d) (i j : Fin d) :
    corrected k a b Q B i j = B i j - (split k a b i + split k a b j)*Q i j := by
  rw [corrected,diag,Matrix.sub_apply,Matrix.add_apply,Matrix.diagonal_mul,
    Matrix.mul_diagonal,add_mul,mul_comm (Q i j)]

#print axioms Fixed.cost
#print axioms Fixed.price
#print axioms Fixed.secant
#print axioms Fixed.corrected

end Hinge
end
end Landau.Sharp
