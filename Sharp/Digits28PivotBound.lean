module
public import Sharp.Digits28PivotVerify
@[expose] public section
namespace Landau.Sharp.Digits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace D3.Pivot
open Term

open Set
def costH (x d : ℝ) := (H X Y).eval x d
def costC (x d : ℝ) := (K X Y).eval x d
def slopeH (x d : ℝ) := (H X Y).dx.eval x d
def slopeC (x d : ℝ) := (K X Y).dx.eval x d

theorem costH_start (d : ℝ) : costH 0 d = 0 := by
  simp [costH,H,H0,H1,H2,H3,H4,H5,eval]
theorem costC_start (d : ℝ) : costC 0 d = 0 := by
  simp [costC,K,K0,K1,K2,K3,K4,K5,eval]

theorem costH_derivative (x d : ℝ) :
    HasDerivAt (fun t => costH t d) (slopeH x d) x :=
  (H X Y).derivative x d
theorem costC_derivative (x d : ℝ) :
    HasDerivAt (fun t => costC t d) (slopeC x d) x :=
  (K X Y).derivative x d

theorem bounds {x d : ℝ} (hx : 0 ≤ x) (ht : x ≤ 1/39) (hd : 0 ≤ d) (he : d ≤ 1/200) :
    0 ≤ hot.eval x d ∧ 0 ≤ cold.eval x d := by
  have hu : x ∈ Icc times.lo times.hi := by
    norm_num [times,Segment.lo,Segment.hi]
    exact ⟨hx,ht⟩
  have hv : d ∈ Icc widths.lo widths.hi := by
    norm_num [widths,Segment.lo,Segment.hi]
    exact ⟨hd,he⟩
  have ha : times.lo < times.hi := by norm_num [times,Segment.lo,Segment.hi]
  have hb : widths.lo < widths.hi := by norm_num [widths,Segment.lo,Segment.hi]
  exact ⟨nonneg (by decide) (by decide) check_hot ha hb hu hv,
    nonneg (by decide) (by decide) check_cold ha hb hu hv⟩

#print axioms bounds
#print axioms costH_derivative

end D3.Pivot

end
end Landau.Sharp.Digits
