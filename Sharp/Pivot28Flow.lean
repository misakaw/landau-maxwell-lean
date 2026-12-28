module
public import Sharp.Pivot28Bill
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

namespace Prompt.Pivot
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ κ : ℝ}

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
  simp [basis,axis,baseH,baseC,Axial.timeX,Digits.D3.Pivot.costH_start,Digits.D3.Pivot.costC_start]

theorem rate_bound (hz : Zone (Axial.timeX t) (diffusivity μ₀ k))
    (hx : Axial.timeX t ≤ 1/39) (hd : diffusivity μ₀ k ≤ 1/200)
    (hi : i ≠ k) (hj : j ≠ k) (he : i ≠ j)
    (h₁ : charge μ₀ k t k = taxH (Axial.timeX t) (diffusivity μ₀ k))
    (h₂ : charge μ₀ k t i+charge μ₀ k t j ≤ taxC (Axial.timeX t) (diffusivity μ₀ k))
    (hw : ∀ m, 0 < w m) (hw' : w i = w j) :
    ∑ m, w m*charge μ₀ k t m ≤ ∑ m, w m*
      (basisRate k (diffusivity μ₀ k) t m-loss (basis k (diffusivity μ₀ k) t) m) := by
  obtain ⟨hu,hv⟩ := rates hz.pos.le hx hz.low hd
  rw [Early.triple hi hj he,Early.triple hi hj he,h₁]
  simp [basis,basisRate,axis_loss Early.h3,axis,hi,hj,order,Axial.n,← hw']
  linarith only [mul_le_mul_of_nonneg_left hu (hw k).le,
    mul_le_mul_of_nonneg_left hv (hw i).le,mul_le_mul_of_nonneg_left h₂ (hw i).le]

#print axioms rate_bound
#print axioms basis_diff

end Prompt.Pivot

end Dual

end
end Landau.Sharp
