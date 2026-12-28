module
public import Sharp.TriMoment28Model
public import Sharp.Digits28UniCovData
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Cov
open Digits.Uni.Cov

local macro "check_drift" t:ident : tactic => `(tactic|
  (norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,$t:ident] <;> ring))

theorem drift_k1 (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .k1) = weighted q (features indices w) (coefficients .k1) := by
  check_drift r0

theorem drift_ka (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .ka) = weighted q (features indices w) (coefficients .ka) := by
  check_drift r1

theorem drift_kd (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kd) = weighted q (features indices w) (coefficients .kd) := by
  check_drift r2

theorem drift_kg (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kg) = weighted q (features indices w) (coefficients .kg) := by
  check_drift r3

theorem drift_kj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kj) = weighted q (features indices w) (coefficients .kj) := by
  check_drift r4

theorem drift_kaa (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kaa) = weighted q (features indices w) (coefficients .kaa) := by
  check_drift r5

theorem drift_kad (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kad) = weighted q (features indices w) (coefficients .kad) := by
  check_drift r6

theorem drift_kag (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kag) = weighted q (features indices w) (coefficients .kag) := by
  check_drift r7

theorem drift_kaj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kaj) = weighted q (features indices w) (coefficients .kaj) := by
  check_drift r8

theorem drift_kbb (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kbb) = weighted q (features indices w) (coefficients .kbb) := by
  check_drift r9

theorem drift_kbh (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kbh) = weighted q (features indices w) (coefficients .kbh) := by
  check_drift r10

theorem drift_kcc (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kcc) = weighted q (features indices w) (coefficients .kcc) := by
  check_drift r11

theorem drift_kci (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kci) = weighted q (features indices w) (coefficients .kci) := by
  check_drift r12

theorem drift_kdd (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kdd) = weighted q (features indices w) (coefficients .kdd) := by
  check_drift r13

theorem drift_kdg (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kdg) = weighted q (features indices w) (coefficients .kdg) := by
  check_drift r14

theorem drift_kdj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kdj) = weighted q (features indices w) (coefficients .kdj) := by
  check_drift r15

theorem drift_kee (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kee) = weighted q (features indices w) (coefficients .kee) := by
  check_drift r16

theorem drift_kek (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kek) = weighted q (features indices w) (coefficients .kek) := by
  check_drift r17

theorem drift_kgg (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kgg) = weighted q (features indices w) (coefficients .kgg) := by
  check_drift r18

theorem drift_kgj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kgj) = weighted q (features indices w) (coefficients .kgj) := by
  check_drift r19

theorem drift_khh (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .khh) = weighted q (features indices w) (coefficients .khh) := by
  check_drift r20

theorem drift_kii (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kii) = weighted q (features indices w) (coefficients .kii) := by
  check_drift r21

theorem drift_kjj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kjj) = weighted q (features indices w) (coefficients .kjj) := by
  check_drift r22

theorem drift_kkk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kkk) = weighted q (features indices w) (coefficients .kkk) := by
  check_drift r23

theorem drift_kaag (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kaag) = weighted q (features indices w) (coefficients .kaag) := by
  check_drift r24

theorem drift_kaaj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kaaj) = weighted q (features indices w) (coefficients .kaaj) := by
  check_drift r25

theorem drift_kabh (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kabh) = weighted q (features indices w) (coefficients .kabh) := by
  check_drift r26

theorem drift_kaci (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kaci) = weighted q (features indices w) (coefficients .kaci) := by
  check_drift r27

theorem drift_kadg (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kadg) = weighted q (features indices w) (coefficients .kadg) := by
  check_drift r28

theorem drift_kadj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kadj) = weighted q (features indices w) (coefficients .kadj) := by
  check_drift r29

theorem drift_kaek (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kaek) = weighted q (features indices w) (coefficients .kaek) := by
  check_drift r30

theorem drift_kagg (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kagg) = weighted q (features indices w) (coefficients .kagg) := by
  check_drift r31

theorem drift_kagj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kagj) = weighted q (features indices w) (coefficients .kagj) := by
  check_drift r32

theorem drift_kahh (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kahh) = weighted q (features indices w) (coefficients .kahh) := by
  check_drift r33

theorem drift_kaii (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kaii) = weighted q (features indices w) (coefficients .kaii) := by
  check_drift r34

end Cov

end
end Landau.Sharp.TriMoment
