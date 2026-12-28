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

theorem drift_kgjj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kgjj) = weighted q (features indices w) (coefficients .kgjj) := by
  check_drift r70

theorem drift_kgkk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kgkk) = weighted q (features indices w) (coefficients .kgkk) := by
  check_drift r71

theorem drift_khhj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .khhj) = weighted q (features indices w) (coefficients .khhj) := by
  check_drift r72

theorem drift_khik (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .khik) = weighted q (features indices w) (coefficients .khik) := by
  check_drift r73

theorem drift_kiij (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kiij) = weighted q (features indices w) (coefficients .kiij) := by
  check_drift r74

theorem drift_kjjj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kjjj) = weighted q (features indices w) (coefficients .kjjj) := by
  check_drift r75

theorem drift_kjkk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kjkk) = weighted q (features indices w) (coefficients .kjkk) := by
  check_drift r76

theorem drift_kaagg (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kaagg) = weighted q (features indices w) (coefficients .kaagg) := by
  check_drift r77

theorem drift_kaagj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kaagj) = weighted q (features indices w) (coefficients .kaagj) := by
  check_drift r78

theorem drift_kaahh (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kaahh) = weighted q (features indices w) (coefficients .kaahh) := by
  check_drift r79

theorem drift_kaaii (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kaaii) = weighted q (features indices w) (coefficients .kaaii) := by
  check_drift r80

theorem drift_kaajj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kaajj) = weighted q (features indices w) (coefficients .kaajj) := by
  check_drift r81

theorem drift_kaakk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kaakk) = weighted q (features indices w) (coefficients .kaakk) := by
  check_drift r82

theorem drift_kabgh (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kabgh) = weighted q (features indices w) (coefficients .kabgh) := by
  check_drift r83

theorem drift_kabhj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kabhj) = weighted q (features indices w) (coefficients .kabhj) := by
  check_drift r84

theorem drift_kabik (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kabik) = weighted q (features indices w) (coefficients .kabik) := by
  check_drift r85

theorem drift_kacgi (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kacgi) = weighted q (features indices w) (coefficients .kacgi) := by
  check_drift r86

theorem drift_kachk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kachk) = weighted q (features indices w) (coefficients .kachk) := by
  check_drift r87

theorem drift_kacij (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kacij) = weighted q (features indices w) (coefficients .kacij) := by
  check_drift r88

theorem drift_kadgg (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kadgg) = weighted q (features indices w) (coefficients .kadgg) := by
  check_drift r89

theorem drift_kadgj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kadgj) = weighted q (features indices w) (coefficients .kadgj) := by
  check_drift r90

theorem drift_kadhh (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kadhh) = weighted q (features indices w) (coefficients .kadhh) := by
  check_drift r91

theorem drift_kadii (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kadii) = weighted q (features indices w) (coefficients .kadii) := by
  check_drift r92

theorem drift_kadjj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kadjj) = weighted q (features indices w) (coefficients .kadjj) := by
  check_drift r93

theorem drift_kadkk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kadkk) = weighted q (features indices w) (coefficients .kadkk) := by
  check_drift r94

theorem drift_kaegk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kaegk) = weighted q (features indices w) (coefficients .kaegk) := by
  check_drift r95

theorem drift_kaehi (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kaehi) = weighted q (features indices w) (coefficients .kaehi) := by
  check_drift r96

theorem drift_kaejk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kaejk) = weighted q (features indices w) (coefficients .kaejk) := by
  check_drift r97

theorem drift_kaggg (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kaggg) = weighted q (features indices w) (coefficients .kaggg) := by
  check_drift r98

theorem drift_kaggj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kaggj) = weighted q (features indices w) (coefficients .kaggj) := by
  check_drift r99

theorem drift_kaghh (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kaghh) = weighted q (features indices w) (coefficients .kaghh) := by
  check_drift r100

theorem drift_kagii (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kagii) = weighted q (features indices w) (coefficients .kagii) := by
  check_drift r101

theorem drift_kagjj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kagjj) = weighted q (features indices w) (coefficients .kagjj) := by
  check_drift r102

theorem drift_kagkk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kagkk) = weighted q (features indices w) (coefficients .kagkk) := by
  check_drift r103

theorem drift_kahhj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kahhj) = weighted q (features indices w) (coefficients .kahhj) := by
  check_drift r104

end Cov

end
end Landau.Sharp.TriMoment
