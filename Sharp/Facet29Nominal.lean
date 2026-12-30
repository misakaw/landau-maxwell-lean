module
public import Sharp.Facet29Pair
@[expose] public section
namespace Landau.Sharp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Facet

open Crate (Quota)
open Digits.Vector (Expr)
open Quarry (Index Param)
open Market (Window box)
variable {j t v r s : ℝ}

open Set
def pZ (j s : ℝ) := 1-j*s/2-j*(1-2*j)*s^2/6
def pZd (j s : ℝ) := -(j/2)-j*(1-2*j)*s/3
def pC (j s : ℝ) := 1-5*j*s/3+(9*j-2)*j*s^2/4
def pCd (j s : ℝ) := -(5*j/3)+(9*j-2)*j*s/2

structure Bounds (j s Z Zd C₀ C₀d : ℝ) : Prop where
  Zbound : |Z-pZ j s| ≤ 3/100000
  Zdbound : |Zd-pZd j s| ≤ 8/10000
  Cbound : |C₀-pC j s| ≤ 7/100000
  Cdbound : |C₀d-pCd j s| ≤ 22/10000

theorem nominal (hj : j ∈ Icc (0:ℝ) (1/3)) (hs : s ∈ Icc (0:ℝ) (103/1000)) :
    |pZ j s| ≤ 104/100 ∧ |pZd j s| ≤ 20/100 ∧
    |pC j s| ≤ 108/100 ∧ |pCd j s| ≤ 68/100 := by
  have hj₂ : 0 ≤ 1-2*j := by linarith [hj.2]
  have hk : -2 ≤ 9*j-2 := by linarith [hj.1]
  have hl : 9*j-2 ≤ 1 := by linarith [hj.2]
  have hjs := mul_nonneg hj.1 hs.1
  have hjs' := mul_le_mul hj.2 hs.2 hs.1 (by norm_num)
  have hs₂ := mul_nonneg hjs hs.1
  have hs₂' := mul_le_mul hjs' hs.2 hs.1 (by norm_num)
  have hp : 1-2*j ≤ 1 := by linarith [hj.1]
  have h₁ := mul_le_mul_of_nonneg_right hp hjs
  have h₂ := mul_le_mul_of_nonneg_right hp hs₂
  have h₃ := mul_nonneg hj₂ hjs
  have h₄ := mul_nonneg hj₂ hs₂
  have hc₁ := mul_le_mul_of_nonneg_right hk hjs
  have hc₂ := mul_le_mul_of_nonneg_right hl hjs
  have hc₃ := mul_le_mul_of_nonneg_right hk hs₂
  have hc₄ := mul_le_mul_of_nonneg_right hl hs₂
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;>
    simp only [pZ,pZd,pC,pCd] <;> linarith [hj.1,hj.2]

#print axioms nominal

end Facet
end
end Landau.Sharp
