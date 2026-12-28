module
public import Sharp.TriMoment28Align
public import Sharp.TriSpeed28TreeCost
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

namespace Rotation
open scoped Matrix
open TriGauss (hotDiag mixCovariance)
variable {s : ℝ} {N : ℕ}

abbrev chartMat := boostMat chartDrift

theorem width_speed_hotDiag (hs : s ∈ Ioc (0:ℝ) (77/1521)) (i j : Fin 3) :
    HasDerivAt (fun r => hotDiag (Estimates.width (root r)) i j)
      (chartMat (hotDiag s) (target s) i j) s := by
  have he : HasDerivAt (fun r => Estimates.width (root r)) 1 s :=
    (hasDerivAt_id' s).congr_of_eventuallyEq (width_near hs)
  have h₀ := hasDerivAt_const s (0:ℝ)
  have h₁ := hasDerivAt_const s (1:ℝ)
  fin_cases i <;> fin_cases j <;>
    norm_num [hotDiag,target,Matrix.diagonal_apply,chartMat,boostMat,chartDrift] <;>
    first | exact he | exact h₀ | exact h₁

theorem speed_Q1 (hs : s ∈ Ioc (0:ℝ) (77/1521)) (hn : 0 < N)
    (σ : Pattern N) (l : ℝ) (i j : Fin 3) :
    HasDerivAt (fun r => Q1 (root r) l N σ i j)
      (chartMat (Q1 (root s) l N σ) (P1 (root s) l N σ) i j) s := by
  have he : HasDerivAt (fun r => Estimates.width (root r)) 1 s :=
    (hasDerivAt_id' s).congr_of_eventuallyEq (width_near hs)
  have hd := (((he.mul_const l).const_sub 1).mul (speed_reduced hs hn σ i j)).add
    ((width_speed_hotDiag hs i j).const_mul l)
  apply hd.congr_deriv
  have hg : gap (root s) N σ = target s - reduced (root s) N σ := by
    rw [gap,deltaChart,reduced,width_id hs]
  simp only [chartMat,boostMat,Matrix.of_apply,Q1,P1,mixCovariance,hg,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul,width_id hs]
  ring

theorem rescale_identity (hs : 0 < s) :
    rescale s ((s*s) • (1 : TriGauss.Mat)) = hotDiag s := by
  have hx := Real.sqrt_pos.mpr hs
  ext i j
  rw [rescale_apply,hotDiag,Matrix.diagonal_apply,Matrix.smul_apply,smul_eq_mul]
  by_cases h : i = j
  · subst j
    simp only [Matrix.one_apply_eq,ite_true,mul_one]
    by_cases h : i = 0
    · simp only [factorAt,h,ite_true]
      field_simp
    simp only [factorAt,h,ite_false]
    field_simp
    rw [Real.sq_sqrt hs.le]
  simp [h]

theorem rescale_add (s : ℝ) (B C : TriGauss.Mat) :
    rescale s (B+C) = rescale s B + rescale s C := by
  rw [rescale,Matrix.mul_add,Matrix.add_mul]
  rfl

theorem chart_scale (s a : ℝ) (B : TriGauss.Mat) :
    rescale s (a • B) = a • rescale s B := by
  rw [rescale,Matrix.mul_smul,Matrix.smul_mul]
  rfl

theorem Q3_eq (hq : q ∈ Ico (1/2:ℝ) 1)
    (l η z : ℝ) (σ : Pattern N) (τ : BoolPattern N) :
    Q3 q (Estimates.width q*l) η z N σ τ =
      Q1 q l N σ + z • P3 q η N σ τ := by
  rw [Q3,physicalCov,blend,rescale_add,rescale_add,
    show Estimates.width q*l*Estimates.width q = l*(Estimates.width q*Estimates.width q) by ring,
    ← smul_smul,chart_scale,chart_scale,rescale_identity (width_pos hq),chart_scale]
  rfl

theorem speed_Q3 (hq : q ∈ Ico (1/2:ℝ) 1)
    (l η z : ℝ) (σ : Pattern N) (τ : BoolPattern N) (i j : Fin 3) :
    HasDerivAt (fun r => Q3 q (Estimates.width q*l) η r N σ τ i j)
      (P3 q η N σ τ i j) z := by
  simp only [Q3_eq hq,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  simpa only [one_mul] using (((hasDerivAt_id' z).mul_const (P3 q η N σ τ i j)).const_add
    (Q1 q l N σ i j))

end Rotation

#print axioms Rotation.speed_Q1
#print axioms Rotation.Q3_eq
#print axioms Rotation.speed_Q3

end
end Landau.Sharp.TriMoment
