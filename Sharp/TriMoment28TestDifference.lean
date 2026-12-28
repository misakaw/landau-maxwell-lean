module
public import Sharp.TriMoment28Input
public import Sharp.Digits28UniCovDifference
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Cov

namespace Difference
open Digits.Uni.Cov

set_option maxHeartbeats 98000000 in
set_option maxRecDepth 32000 in
theorem certificate :
    Sparse.check (2^70) indices Difference.row 32 raw.diffSq = true := by
  rfl

theorem expansion (q : ℝ) (w : Vars) :
    (realAt q w).diffSq = 32 * weighted q (features indices w) Difference.row := by
  have h := Sparse.check_ok (by decide) certificate q w
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at h
  exact h

#print axioms expansion

end Difference

namespace Trace
open Digits.Uni.Cov

set_option maxHeartbeats 98000000 in
set_option maxRecDepth 32000 in
theorem certificate :
    Sparse.check (2^70) indices Trace.row 1 raw.trace2 = true := by
  rfl

theorem expansion (q : ℝ) (w : Vars) :
    (realAt q w).trace2 = 1 * weighted q (features indices w) Trace.row := by
  have h := Sparse.check_ok (by decide) certificate q w
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at h
  exact h

#print axioms expansion

end Trace

namespace TraceSq
open Digits.Uni.Cov

set_option maxHeartbeats 98000000 in
set_option maxRecDepth 32000 in
theorem certificate :
    Sparse.check (2^70) indices TraceSq.row 1 raw.trace4 = true := by
  rfl

theorem expansion (q : ℝ) (w : Vars) :
    (realAt q w).trace4 = 1 * weighted q (features indices w) TraceSq.row := by
  have h := Sparse.check_ok (by decide) certificate q w
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at h
  exact h

#print axioms expansion

end TraceSq

end Cov

end
end Landau.Sharp.TriMoment
