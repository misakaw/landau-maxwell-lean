module
public import Sharp.TriMoment28Input
public import Sharp.Digits28UniSideCold
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Side

namespace Cold
open Digits.Uni.Side

set_option maxHeartbeats 98000000 in
set_option maxRecDepth 32000 in
theorem certificate :
    Sparse.check (2^70) indices Cold.row 4 raw.cold = true := by
  rfl

theorem expansion (q : ℝ) (w : Vars) :
    (realAt q w).cold = 4 * weighted q (features indices w) Cold.row := by
  have h := Sparse.check_ok (by decide) certificate q w
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at h
  exact h

#print axioms expansion

end Cold

namespace Angle
open Digits.Uni.Side

set_option maxHeartbeats 98000000 in
set_option maxRecDepth 32000 in
theorem certificate :
    Sparse.check (2^70) indices Angle.row 1 raw.angle = true := by
  rfl

theorem expansion (q : ℝ) (w : Vars) :
    (realAt q w).angle = 1 * weighted q (features indices w) Angle.row := by
  have h := Sparse.check_ok (by decide) certificate q w
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at h
  exact h

#print axioms expansion

end Angle

namespace Direct
open Digits.Uni.Side

set_option maxHeartbeats 98000000 in
set_option maxRecDepth 32000 in
theorem certificate :
    Sparse.check (2^70) indices Direct.row 1 raw.direct = true := by
  rfl

theorem expansion (q : ℝ) (w : Vars) :
    (realAt q w).direct = 1 * weighted q (features indices w) Direct.row := by
  have h := Sparse.check_ok (by decide) certificate q w
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at h
  exact h

#print axioms expansion

end Direct

namespace Fourth
open Digits.Uni.Side

set_option maxHeartbeats 98000000 in
set_option maxRecDepth 32000 in
theorem certificate :
    Sparse.check (2^70) indices Fourth.row 1 raw.fourth = true := by
  rfl

theorem expansion (q : ℝ) (w : Vars) :
    (realAt q w).fourth = 1 * weighted q (features indices w) Fourth.row := by
  have h := Sparse.check_ok (by decide) certificate q w
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at h
  exact h

#print axioms expansion

end Fourth

end Side

end
end Landau.Sharp.TriMoment
