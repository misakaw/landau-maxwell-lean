module

public import Landau.Quadratics
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! Coordinate and rotation derivatives on real velocity space. -/

namespace Landau.Velocity
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

abbrev Space (d : ℕ) := Fin d → ℝ
abbrev Scalar (d : ℕ) := Space d → ℝ

variable {d : ℕ}
def e (i : Fin d) : Space d := fun j => if i = j then 1 else 0
def D (i : Fin d) (f : Scalar d) (x : Space d) := fderiv ℝ f x (e i)
def rot (i j : Fin d) (f : Scalar d) (x : Space d) := x i * D j f x - x j * D i f x

variable (i j k : Fin d) {f g : Space d → ℝ} (x : Space d)

@[fun_prop]
theorem smooth_D (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (D i f) :=
  (hf.fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).clm_apply contDiff_const

@[fun_prop]
theorem smooth_rot (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (rot i j f) := by
  exact ((contDiff_apply ℝ (fun _ : Fin d => ℝ) i).mul (smooth_D j hf)).sub
    ((contDiff_apply ℝ (fun _ : Fin d => ℝ) j).mul (smooth_D i hf))

theorem D_coord :
    D i (fun y : Space d => y j) x = if i = j then 1 else 0 := by
  unfold D
  rw [(hasFDerivAt_apply (𝕜 := ℝ) j x).fderiv]
  rfl

theorem D_const (a : ℝ) : D i (fun _ : Space d => a) x = 0 := by simp [D]

theorem D_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    D i (fun y => f y*g y) x = D i f x * g x + f x * D i g x := by
  unfold D
  rw [fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  change f x * fderiv ℝ g x (e i) + g x * fderiv ℝ f x (e i) = _
  ring

theorem D_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    D i (fun y => f y+g y) x = D i f x + D i g x := by
  unfold D
  rw [fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

theorem D_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    D i (fun y => f y-g y) x = D i f x - D i g x := by
  unfold D
  rw [fderiv_fun_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

theorem D_pow (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    D i (fun y => f y ^ n) x = (n:ℝ) * f x ^ (n-1) * D i f x := by
  unfold D
  rw [fderiv_fun_pow n (hf.differentiable (by simp) x)]
  simp [nsmul_eq_mul]

theorem D_exp (hf : ContDiff ℝ ∞ f) :
    D i (fun y => Real.exp (f y)) x = Real.exp (f x) * D i f x := by
  unfold D
  change fderiv ℝ (Real.exp ∘ f) x _ = _
  rw [((Real.hasDerivAt_exp _).comp_hasFDerivAt x
    (hf.differentiable (by simp) x).hasFDerivAt).fderiv]
  rfl

theorem D_sum {ι : Type*} (s : Finset ι) (u : ι → Scalar d)
    (hu : ∀ r ∈ s, ContDiff ℝ ∞ (u r)) :
    D i (fun y => ∑ r ∈ s, u r y) x = ∑ r ∈ s, D i (u r) x := by
  unfold D
  rw [fderiv_fun_sum (fun r hr => (hu r hr).differentiable (by simp) x)]
  simp

theorem D_second (hf : ContDiff ℝ ∞ f) :
    D i (D j f) x = fderiv ℝ (fderiv ℝ f) x (e i) (e j) := by
  have hh : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  unfold D
  rw [fderiv_clm_apply (hh.differentiable (by simp) x)
    (differentiableAt_const (c := e j))]
  simp

theorem D_comm (hf : ContDiff ℝ ∞ f) :
    D i (D j f) x = D j (D i f) x := by
  rw [D_second i j x hf, D_second j i x hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

theorem D_rot (hf : ContDiff ℝ ∞ f) :
    D k (rot i j f) x = rot i j (D k f) x +
      (if k = i then 1 else 0 : ℝ)*D j f x - (if k = j then 1 else 0 : ℝ)*D i f x := by
  unfold rot
  simp (disch := fun_prop) only [D_sub, D_mul, D_coord]
  rw [D_comm k j x hf,D_comm k i x hf]
  ring

theorem rot_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    rot i j (fun y => f y*g y) x = rot i j f x * g x + f x * rot i j g x := by
  unfold rot
  rw [D_mul i x hf hg, D_mul j x hf hg]
  ring

theorem rot_exp (hf : ContDiff ℝ ∞ f) :
    rot i j (fun y => Real.exp (f y)) x = Real.exp (f x) * rot i j f x := by
  unfold rot
  rw [D_exp i x hf, D_exp j x hf]
  ring

end
end Landau.Velocity
