module
public import Sharp.Digits28PivotFirst
public import Sharp.Digits28PivotNext
@[expose] public section
namespace Landau.Sharp.Digits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace D3.Pivot
open Term

open Set
namespace Bar

theorem valid {x r : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/39) (hr : 0 ≤ r) (hv : r ≤ 1/2) :
    0 ≤ (balance X Y).eval x r := by
  have h₀ : x ∈ Icc (Segment.lo ⟨0,1,39⟩) (Segment.hi ⟨0,1,39⟩) := by
    norm_num [Segment.lo,Segment.hi]
    exact ⟨hx,hu⟩
  rcases le_total r (1/4) with h|h
  · apply nonneg (by decide) (by decide) check_First _ _ h₀
    · norm_num [Segment.lo,Segment.hi]
      exact ⟨hr,h⟩
    · norm_num [Segment.lo,Segment.hi]
    norm_num [Segment.lo,Segment.hi]
  apply nonneg (by decide) (by decide) check_Next _ _ h₀
  · norm_num [Segment.lo,Segment.hi]
    exact ⟨h,hv⟩
  · norm_num [Segment.lo,Segment.hi]
  norm_num [Segment.lo,Segment.hi]

#print axioms valid
end Bar

end D3.Pivot

end
end Landau.Sharp.Digits
