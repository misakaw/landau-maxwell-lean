module
public import Sharp.TriMoment28Input
public import Sharp.TriMoment28Merge
public import Sharp.Digits28UniCovGamma
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Cov

namespace Gamma
open Digits.Uni.Cov

set_option maxHeartbeats 98000000 in
set_option maxRecDepth 32000 in
theorem certificate :
    Sparse.fastCheck (2^70) indices Gamma.row 32 raw.gammaSq = true := by
  rfl

theorem expansion (q : ℝ) (w : Vars) :
    (realAt q w).gammaSq = 32 * weighted q (features indices w) Gamma.row := by
  have h := Sparse.fastCheck_ok (by decide) certificate q w
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at h
  exact h

#print axioms expansion

end Gamma

end Cov

end
end Landau.Sharp.TriMoment
