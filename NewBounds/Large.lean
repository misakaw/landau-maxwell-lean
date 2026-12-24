module

public import NewBounds.Young

@[expose] public section

namespace Landau.High.Better
open Landau.Coordinate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000


variable {q : ℝ}

theorem main_term (hq : 4 ≤ q) (X W : ℝ) (hw : X^2+(q+1)^2/q ≤ W^2) :
    2*((q+1)/q)*X + ((q+1)/q)*max 4 (Real.sqrt 2*W) ≤
        21/(10*Real.sqrt q)*W^2 := by
  have hp : 0 < q := by linarith
  have hr : 2 ≤ Real.sqrt q := by
    rw [Real.le_sqrt (by norm_num) hp.le]
    linarith
  have hs := Real.sq_sqrt hp.le
  have h₁ : 4*Real.sqrt q ≤ 8/5*(q+1) := by
    linarith only [hs,mul_nonneg (show 0 ≤ Real.sqrt q-2 by linarith)
      (show 0 ≤ 2*Real.sqrt q-1 by linarith)]
  have h₂ : 21/(10*Real.sqrt q)-3/(5*Real.sqrt q)=3/(2*Real.sqrt q) := by ring
  rw [← add_zero (2*((q+1)/q)*X + _)]
  refine low_or_high (w := 3/(5*Real.sqrt q)) (by positivity)
    (sub_pos.mp (h₂.symm ▸ (by positivity : 0 < 3/(2*Real.sqrt q)))) ?_ ?_ hw
  · field_simp
    have hl := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ q*(q+1))
    linarith only [hl,congrArg (fun x => x*(q+1)^2) hs,
      show 0 ≤ q*(q+1)^2 by positivity]
  rw [h₂]
  field_simp
  linarith only [congrArg (fun x => x*(q+1)^2) hs]

theorem reserve (hq : 4 ≤ q) :
    remainder q 1 (1-1/(2*q)) + 1/128 ≤ 5/(8*q)*((q+1)^2/q) := by
  have hp : 0 < q := by linarith
  have hk := k_pos (show 2 ≤ q by linarith)
  have hmin : 5/6 ≤ q * k q := by
    unfold k
    field_simp
    linarith only [mul_nonneg (show 0 ≤ q-4 by linarith)
      (show 0 ≤ 7*q+5 by linarith)]
  have hE : remainder q 1 (1-1/(2*q)) ≤ (3/5)*(q+1)^2/q^2 := by
    unfold remainder
    rw [sub_sub_cancel]
    field_simp
    linarith only [hmin]
  refine (add_le_add_left hE _).trans ?_
  field_simp
  nlinarith

def largeP (q : ℝ) := 2-21/(10*Real.sqrt q)-5/(8*q)
def largeTheta (q : ℝ) := 1-1/(2*q)

theorem higher (hq : 4 ≤ q) : Certificate q 1 (largeP q) (largeTheta q) := by
  have hp : 0 < q := by linarith
  have hr : 2 ≤ Real.sqrt q := by
    rw [Real.le_sqrt (by norm_num) hp.le]
    linarith
  have h₁ : 21/(10*Real.sqrt q) ≤ 21/20 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have h₂ : 5/(8*q) ≤ 5/32 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have h₃ : 1/(2*q) ≤ 1/8 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  refine ⟨by unfold largeP; linarith,by unfold largeP; exact
      (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity)),
    by unfold largeTheta; linarith, by unfold largeTheta; exact sub_lt_self _ (by positivity),
    by norm_num,?_⟩
  intro X W hw
  have he := (reserve hq).trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left (sq_nonneg X)).trans hw) (by positivity))
  rw [show (6-4*1:ℝ)=2 by norm_num,
    show (1+1:ℝ)^2/(4*q)*(q+1)=(q+1)/q by ring]
  unfold largeP largeTheta
  linarith only [main_term hq X W hw,he]


end
end Landau.High.Better
