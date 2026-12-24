module

public import Landau.AppendixZero
public import Landau.AppendixOne
public import Landau.AppendixTwo

@[expose] public section

/-! The complete determinant table and the one-sided sign checks in
Appendix A. The seven blocks per row have sizes 7, 3, 4, 4, 2, 1, 1. -/

namespace Landau.Plane
open Matrix
noncomputable section
set_option autoImplicit false

structure VerifiedRow (A : Sym7) (B : Sym3) (C D : Sym4) (E : Sym2) (u v : ℝ)
    (a b c d e : ℝ) : Prop where
  first : VerifiedBlock A.full a
  second : VerifiedBlock B.full b
  third : VerifiedBlock C.full c
  fourth : VerifiedBlock D.full d
  fifth : VerifiedBlock E.full e
  sign : 0 < E.g12
  sixth : VerifiedBlock (diagonal (fun _ : Fin 1 => u)) u
  seventh : VerifiedBlock (diagonal (fun _ : Fin 1 => v)) v

theorem appendix_table :
    VerifiedRow PA0 PB0 PC0 PD0 PE0 4262 4 39967291863 3476 222899688 83524 1472 ∧
    VerifiedRow PA1 PB1 PC1 PD1 PE1 2 4 755631114758 15716 238891809 15056 801216 ∧
    VerifiedRow PA2 PB2 PC2 PD2 PE2 1 4 979365699 17424 23983096 99261 1280 := by
  refine ⟨⟨check_A0,check_B0,check_C0,check_D0,check_E0,by norm_num [PE0],
      verifyScalar (by norm_num),verifyScalar (by norm_num)⟩,
    ⟨check_A1,check_B1,check_C1,check_D1,check_E1,by norm_num [PE1],
      verifyScalar (by norm_num),verifyScalar (by norm_num)⟩,
    ⟨check_A2,check_B2,check_C2,check_D2,check_E2,by norm_num [PE2],
      verifyScalar (by norm_num),verifyScalar (by norm_num)⟩⟩

/-- The row entries above are the ones contracted in the proof of (19). -/
def rowValue (A : Sym7) (B : Sym3) (C D : Sym4) (E : Sym2) (u v : ℝ)
    (m : Moments) (a : ℝ) :=
  A.tracePair (m.GA a) + B.tracePair (m.GB a) + C.tracePair (m.GC a) +
    D.tracePair (m.GD a) + E.tracePair (m.GE a) + u * m.gu a + v * (1-a)^2

theorem exact_table_identity (m : Moments) (a : ℝ) :
    768 * a^2 * (-m.phi a / 2 - m.prod a) =
      3 * m.rAr a +
      a^2 * rowValue PA0 PB0 PC0 PD0 PE0 4262 4 m a +
      a*(1-a) * rowValue PA1 PB1 PC1 PD1 PE1 2 4 m a +
      (1-a)^2 * rowValue PA2 PB2 PC2 PD2 PE2 1 4 m a :=
  m.exact_identity a

end
end Landau.Plane
