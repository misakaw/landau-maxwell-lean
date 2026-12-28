module
public import Sharp.Digits28Swap
public import Sharp.Digits28First
public import Sharp.Digits28Next
public import Sharp.Digits28Tail
public import Sharp.Digits28Axis
@[expose] public section
namespace Landau.Sharp.Digits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace D3
open Term

open Set
variable {x d : ℝ}

theorem late (hx : 1/16 ≤ x) (ht : x ≤ 13/50) (hd : 0 ≤ d) (he : d ≤ 1/5) :
    0 ≤ (margin X Y).eval x d := by
  have h₀ : x ∈ Icc (Segment.lo ⟨25,104,400⟩) (Segment.hi ⟨25,104,400⟩) := by
    norm_num [Segment.lo,Segment.hi]
    exact ⟨hx,ht⟩
  rcases le_total d (1/50) with h|h
  · apply nonneg (by decide) (by decide) check_First _ _ h₀
    · norm_num [Segment.lo,Segment.hi]
      exact ⟨hd,h⟩
    · norm_num [Segment.lo,Segment.hi]
    norm_num [Segment.lo,Segment.hi]
  apply nonneg (by decide) (by decide) check_Next _ _ h₀
  · norm_num [Segment.lo,Segment.hi]
    exact ⟨h,he⟩
  · norm_num [Segment.lo,Segment.hi]
  norm_num [Segment.lo,Segment.hi]

theorem tail (hx : 0 ≤ x) (ht : x ≤ 1/16) (he : d ≤ 1/5)
    (h : 9/10*x-11*x^2 ≤ d) : 0 ≤ (margin X Y).eval x d := by
  let d₀ := d-(9/10*x-11*x^2)
  have hd : d₀ ∈ Icc (0:ℝ) (1/5) := by
    refine ⟨sub_nonneg.mpr h,(sub_le_self d ?_).trans he⟩
    nlinarith only [hx,mul_le_mul_of_nonneg_right ht hx]
  have hh := nonneg (x:=x) (y:=d₀) (by decide) (by decide) check_Tail
    (by norm_num [Segment.lo,Segment.hi]) (by norm_num [Segment.lo,Segment.hi])
    (by norm_num [Segment.lo,Segment.hi];exact ⟨hx,ht⟩)
    (by norm_num [Segment.lo,Segment.hi];exact hd)
  rw [plug_margin] at hh
  have hz : (Y+(((Term.val 9)*X)/10)-11*X^2).eval x d₀ = d := by
    norm_num [eval,d₀]
    ring
  rw [hz,eval_X] at hh
  exact hh

theorem axis (hx : 0 < x) (ht : x ≤ 1/16) (hd : 0 ≤ d)
    (h : d ≤ x^3) : 0 ≤ (margin X Y).eval x d := by
  have he : d/x^3 ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_iff₀ (by positivity : 0 < x^3)).mpr (by rw [one_mul];exact h)⟩
  have hh := nonneg (x:=x) (y:=d/x^3) (by decide) (by decide) check_Axis
    (by norm_num [Segment.lo,Segment.hi]) (by norm_num [Segment.lo,Segment.hi])
    (by norm_num [Segment.lo,Segment.hi];exact ⟨hx.le,ht⟩)
    (by norm_num [Segment.lo,Segment.hi];exact he)
  rw [plug_margin,eval_X,eval_mul,eval_pow,eval_X,eval_Y,mul_div_cancel₀ _ (by positivity)] at hh
  exact hh

def Safe (x d : ℝ) : Prop := 1/16 ≤ x ∨ 9/10*x-11*x^2 ≤ d ∨ d ≤ x^3

theorem cleared (hx : 0 < x) (ht : x ≤ 13/50) (hd : 0 ≤ d) (he : d ≤ 1/5)
    (h : Safe x d) : 0 ≤ (margin X Y).eval x d := by
  rcases le_total (1/16) x with h₀|h₀
  · exact late h₀ ht hd he
  rcases h with h|h|h
  · exact late h ht hd he
  · exact tail hx.le h₀ he h
  exact axis hx h₀ hd h

#print axioms cleared

end D3

end
end Landau.Sharp.Digits
