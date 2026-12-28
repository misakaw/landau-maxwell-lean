module
public import Sharp.Early28Base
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

namespace Early
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T : ℝ}

variable {F : Space 3}

def Fits (k : Fin 3) (T s : ℝ) (F : Space 3) : Prop :=
  F k ≤ s^3/6 + T^3/100 ∧
  ∀ i j, i ≠ k → j ≠ k → i ≠ j →
    F i + F j ≤ 111/4*s^2 + T^2/25

theorem hot_pos (hs : s ∈ Ioc 0 T) : 0 ≤ hot T s := by
  have h := hs.1
  have hT := h.trans_le hs.2
  unfold hot
  positivity

theorem cold_pos (hs : s ∈ Ioc 0 T) : 0 ≤ cold T s := by
  have h := hs.1
  unfold cold
  positivity

theorem hot_small (hs : s ∈ Ioc 0 T) (hT : T ≤ 1/100) :
    2*hot T s ≤ T^2/25 := by
  have ht := hs.1.trans_le hs.2
  have h : hot T s ≤ hot T T :=
    add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1.le hs.2 4) (by norm_num))
      (mul_le_mul_of_nonneg_left hs.2 (by positivity))
  rw [limit_hot] at h
  have hr := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hT 2) (sq_nonneg T)
  nlinarith only [h,hr,sq_nonneg T]

theorem weighted (hs : s ∈ Ioc 0 T) (hT : T ≤ 1/100) (hF : Fits k T s F)
    {w : Space 3} (hw : ∀ m, 0 < w m)
    (he : ∀ i j, i ≠ k → j ≠ k → w i = w j) :
    ∑ i, w i*(loss (poly k T s) i + F i - speed k T s i) ≤ 0 := by
  obtain ⟨i,j,hi,hj,hij⟩ := pair k
  have h₁ : -4*hot T s + 2*cold T s + F k - dHot T s ≤ 0 := by
    have ht := hs.1.trans_le hs.2
    have hu := mul_le_mul_of_nonneg_left hs.2 (sq_nonneg T)
    unfold dHot cold
    linarith only [hot_pos hs,hF.1,hu,pow_pos hs.1 3,pow_pos ht 3]
  have h₂ : 2*(hot T s-3*cold T s) + (F i+F j) - 2*dCold T s ≤ 0 := by
    unfold dCold
    linarith only [cold_pos hs,hot_small hs hT,hF.2 i j hi hj hij,sq_nonneg s]
  rw [triple hi hj hij]
  simp [poly,speed,axis_loss (by decide : 2 ≤ 3),axis,hi,hj,order,Axial.n,← he i j hi hj]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (hw k).le h₁,
    mul_nonpos_of_nonneg_of_nonpos (hw i).le h₂]

#print axioms weighted

end Early

end Dual

end
end Landau.Sharp
