module
public import Sharp.Charge28Sign
public import Sharp.Charge28Bill
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Prompt
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ : ℝ}

variable {A B : ℝ} {w : Space 3}

def basis (k : Fin 3) (δ t : ℝ) :=
  axis k (baseH (Axial.timeX t) δ) (baseC (Axial.timeX t) δ/2)
def basisRate (k : Fin 3) (δ t : ℝ) :=
  axis k (rateH (Axial.timeX t) δ) (rateC (Axial.timeX t) δ/2)

theorem basis_diff (k : Fin 3) (δ t : ℝ) (i : Fin 3) :
    HasDerivAt (fun s => basis k δ s i) (basisRate k δ t i) t := by
  by_cases hi : i = k
  · simp only [basis,basisRate,axis,ite_eq_left hi]
    exact baseH_deriv δ t
  simp only [basis,basisRate,axis,ite_eq_right hi]
  exact (baseC_deriv δ t).div_const 2

theorem basis_zero (k : Fin 3) (δ : ℝ) (i : Fin 3) : basis k δ 0 i = 0 := by
  simp [basis,axis,baseH,baseC,Axial.timeX,Digits.D3.costH_start,Digits.D3.costC_start]

theorem rate_bound (hz : Zone (Axial.timeX t) (diffusivity μ₀ k))
    (hi : i ≠ k) (hj : j ≠ k) (he : i ≠ j)
    (h₁ : charge μ₀ k t k = taxH (Axial.timeX t) (diffusivity μ₀ k))
    (h₂ : charge μ₀ k t i+charge μ₀ k t j ≤ taxC (Axial.timeX t) (diffusivity μ₀ k))
    (hw : ∀ m, 0 < w m) (hw' : w i = w j) :
    ∑ m, w m*charge μ₀ k t m ≤ ∑ m, w m*
      (basisRate k (diffusivity μ₀ k) t m-loss (basis k (diffusivity μ₀ k) t) m) := by
  obtain ⟨hu,hv⟩ := rates hz.pos.le hz.hi hz.low hz.top
  rw [Early.triple hi hj he,Early.triple hi hj he,h₁]
  simp [basis,basisRate,axis_loss Early.h3,axis,hi,hj,order,Axial.n,← hw']
  linarith only [mul_le_mul_of_nonneg_left hu (hw k).le,
    mul_le_mul_of_nonneg_left hv (hw i).le,mul_le_mul_of_nonneg_left h₂ (hw i).le]

theorem evolve_eq (hi : i ≠ k) (hj : j ≠ k) (A B T t : ℝ) :
    evolve (axis k A B) T t i = evolve (axis k A B) T t j := by
  rw [evolve,evolve,Early.axis_level k A B i j hi hj]

theorem axis_pay (k : Fin 3) (A B W U : ℝ) :
    (∑ m, axis k A B m*axis k W (U/2) m) = A*W+B*U := by
  obtain ⟨i,j,hi,hj,he⟩ := Early.pair k
  rw [Early.triple hi hj he]
  simp [axis,hi,hj]
  ring

#print axioms rate_bound
#print axioms basis_diff

end Prompt

end Dual

end
end Landau.Sharp
