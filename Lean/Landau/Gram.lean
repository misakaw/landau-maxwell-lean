module

public import Landau.Quadratics
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

/-! Exact Gram positivity, valid in particular for real weighted L² spaces. -/

namespace Landau.Plane
noncomputable section

open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

def gram3 (u1 u2 u3 : E) : Sym3 :=
  ⟨⟪u1, u1⟫, ⟪u1, u2⟫, ⟪u1, u3⟫,
   ⟪u2, u2⟫, ⟪u2, u3⟫,
   ⟪u3, u3⟫⟩

theorem gram3_psd (u1 u2 u3 : E) : (gram3 u1 u2 u3).PSD := by
  intro x1 x2 x3
  have h := real_inner_self_nonneg (x :=
    x1 • u1 + x2 • u2 + x3 • u3)
  dsimp only [Sym3.quad, gram3]
  simp only [inner_add_left, inner_add_right, real_inner_smul_right,
    real_inner_comm] at h ⊢
  refine h.trans_eq ?_
  ring

def gram4 (u1 u2 u3 u4 : E) : Sym4 :=
  ⟨⟪u1, u1⟫, ⟪u1, u2⟫, ⟪u1, u3⟫, ⟪u1, u4⟫,
   ⟪u2, u2⟫, ⟪u2, u3⟫, ⟪u2, u4⟫,
   ⟪u3, u3⟫, ⟪u3, u4⟫,
   ⟪u4, u4⟫⟩

theorem gram4_psd (u1 u2 u3 u4 : E) : (gram4 u1 u2 u3 u4).PSD := by
  intro x1 x2 x3 x4
  have h := real_inner_self_nonneg (x :=
    x1 • u1 + x2 • u2 + x3 • u3 + x4 • u4)
  dsimp only [Sym4.quad, gram4]
  simp only [inner_add_left, inner_add_right, real_inner_smul_right,
    real_inner_comm] at h ⊢
  refine h.trans_eq ?_
  ring

def gram7 (u1 u2 u3 u4 u5 u6 u7 : E) : Sym7 :=
  ⟨⟪u1, u1⟫, ⟪u1, u2⟫, ⟪u1, u3⟫, ⟪u1, u4⟫, ⟪u1, u5⟫, ⟪u1, u6⟫, ⟪u1, u7⟫,
   ⟪u2, u2⟫, ⟪u2, u3⟫, ⟪u2, u4⟫, ⟪u2, u5⟫, ⟪u2, u6⟫, ⟪u2, u7⟫,
   ⟪u3, u3⟫, ⟪u3, u4⟫, ⟪u3, u5⟫, ⟪u3, u6⟫, ⟪u3, u7⟫,
   ⟪u4, u4⟫, ⟪u4, u5⟫, ⟪u4, u6⟫, ⟪u4, u7⟫,
   ⟪u5, u5⟫, ⟪u5, u6⟫, ⟪u5, u7⟫,
   ⟪u6, u6⟫, ⟪u6, u7⟫,
   ⟪u7, u7⟫⟩

theorem gram7_psd (u1 u2 u3 u4 u5 u6 u7 : E) : (gram7 u1 u2 u3 u4 u5 u6 u7).PSD := by
  intro x1 x2 x3 x4 x5 x6 x7
  have h := real_inner_self_nonneg (x :=
    x1 • u1 + x2 • u2 + x3 • u3 + x4 • u4 + x5 • u5 + x6 • u6 + x7 • u7)
  dsimp only [Sym7.quad, gram7]
  simp only [inner_add_left, inner_add_right, real_inner_smul_right,
    real_inner_comm] at h ⊢
  refine h.trans_eq ?_
  ring

end
end Landau.Plane
