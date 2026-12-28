module
public import Sharp.Digits28BoostFirst
public import Sharp.Digits28BoostNext
public import Sharp.Digits28BoostTail
@[expose] public section
namespace Landau.Sharp.Digits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace D3.Boost
open Term

open Set
variable {x d : ℝ}

theorem late (hx : 1/39 ≤ x) (ht : x ≤ 1/16) (hd : 0 ≤ d) (he : d ≤ 9/10) :
    0 ≤ (margin X (X*Y)).eval x d := by
  have h₀ : x ∈ Icc (Segment.lo ⟨16,39,624⟩) (Segment.hi ⟨16,39,624⟩) := by
    norm_num [Segment.lo,Segment.hi]
    exact ⟨hx,ht⟩
  rcases le_total d (1/10) with h|h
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

theorem tail (hx : 0 ≤ x) (ht : x ≤ 1/39) (he : d ≤ 9/10)
    (h : 43/100-11*x ≤ d) : 0 ≤ (margin X (X*Y)).eval x d := by
  let d₀ := d-(43/100-11*x)
  have hd : d₀ ∈ Icc (0:ℝ) (9/10) :=
    ⟨sub_nonneg.mpr h,(sub_le_self d (by linarith only [ht])).trans he⟩
  have hh := nonneg (x:=x) (y:=d₀) (by decide) (by decide) check_Tail
    (by norm_num [Segment.lo,Segment.hi]) (by norm_num [Segment.lo,Segment.hi])
    (by norm_num [Segment.lo,Segment.hi];exact ⟨hx,ht⟩)
    (by norm_num [Segment.lo,Segment.hi];exact hd)
  rw [plug_margin] at hh ⊢
  have hz : (X*(Y+((Term.val 43)/100)-11*X)).eval x d₀ = x*d := by
    rw [eval_mul,eval_X]
    apply congrArg (fun a : ℝ => x*a)
    norm_num [eval,d₀]
    ring
  rw [hz,eval_X] at hh
  rw [eval_X,eval_mul,eval_X,eval_Y]
  exact hh

def Safe (x d : ℝ) : Prop := 1/39 ≤ x ∨ 43/100*x-11*x^2 ≤ d

theorem cleared (hx : 0 < x) (ht : x ≤ 1/16) (hd : 0 ≤ d) (he : d ≤ 9/10*x)
    (h : Safe x d) : 0 ≤ (margin X Y).eval x d := by
  have hr : d/x ≤ 9/10 := (div_le_iff₀ hx).mpr he
  have hh : 0 ≤ (margin X (X*Y)).eval x (d/x) := by
    rcases le_total (1/39) x with h₀|h₀
    · exact late h₀ ht (by positivity) hr
    rcases h with h|h
    · exact late h ht (by positivity) hr
    apply tail hx.le h₀ hr
    rw [le_div_iff₀ hx]
    linarith only [h]
  rw [plug_margin,eval_X,eval_mul,eval_X,eval_Y,mul_div_cancel₀ _ hx.ne'] at hh
  exact hh

#print axioms cleared

end D3.Boost

end
end Landau.Sharp.Digits
