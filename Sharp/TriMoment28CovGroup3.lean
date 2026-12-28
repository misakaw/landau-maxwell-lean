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

theorem drift_kahik (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kahik) = weighted q (features indices w) (coefficients .kahik) := by
  check_drift r105

theorem drift_kaiij (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kaiij) = weighted q (features indices w) (coefficients .kaiij) := by
  check_drift r106

theorem drift_kajjj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kajjj) = weighted q (features indices w) (coefficients .kajjj) := by
  check_drift r107

theorem drift_kajkk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kajkk) = weighted q (features indices w) (coefficients .kajkk) := by
  check_drift r108

theorem drift_kbbgg (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kbbgg) = weighted q (features indices w) (coefficients .kbbgg) := by
  check_drift r109

theorem drift_kbbgj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kbbgj) = weighted q (features indices w) (coefficients .kbbgj) := by
  check_drift r110

theorem drift_kbbhh (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kbbhh) = weighted q (features indices w) (coefficients .kbbhh) := by
  check_drift r111

theorem drift_kbbii (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kbbii) = weighted q (features indices w) (coefficients .kbbii) := by
  check_drift r112

theorem drift_kbbjj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kbbjj) = weighted q (features indices w) (coefficients .kbbjj) := by
  check_drift r113

theorem drift_kbbkk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kbbkk) = weighted q (features indices w) (coefficients .kbbkk) := by
  check_drift r114

theorem drift_kbcgk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kbcgk) = weighted q (features indices w) (coefficients .kbcgk) := by
  check_drift r115

theorem drift_kbchi (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kbchi) = weighted q (features indices w) (coefficients .kbchi) := by
  check_drift r116

theorem drift_kbcjk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kbcjk) = weighted q (features indices w) (coefficients .kbcjk) := by
  check_drift r117

theorem drift_kbdgh (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kbdgh) = weighted q (features indices w) (coefficients .kbdgh) := by
  check_drift r118

theorem drift_kbdhj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kbdhj) = weighted q (features indices w) (coefficients .kbdhj) := by
  check_drift r119

theorem drift_kbdik (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kbdik) = weighted q (features indices w) (coefficients .kbdik) := by
  check_drift r120

theorem drift_kbegi (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kbegi) = weighted q (features indices w) (coefficients .kbegi) := by
  check_drift r121

theorem drift_kbehk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kbehk) = weighted q (features indices w) (coefficients .kbehk) := by
  check_drift r122

theorem drift_kbeij (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kbeij) = weighted q (features indices w) (coefficients .kbeij) := by
  check_drift r123

theorem drift_kbggh (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kbggh) = weighted q (features indices w) (coefficients .kbggh) := by
  check_drift r124

theorem drift_kbghj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kbghj) = weighted q (features indices w) (coefficients .kbghj) := by
  check_drift r125

theorem drift_kbgik (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kbgik) = weighted q (features indices w) (coefficients .kbgik) := by
  check_drift r126

theorem drift_kbhhh (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kbhhh) = weighted q (features indices w) (coefficients .kbhhh) := by
  check_drift r127

theorem drift_kbhii (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kbhii) = weighted q (features indices w) (coefficients .kbhii) := by
  check_drift r128

theorem drift_kbhjj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kbhjj) = weighted q (features indices w) (coefficients .kbhjj) := by
  check_drift r129

theorem drift_kbhkk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kbhkk) = weighted q (features indices w) (coefficients .kbhkk) := by
  check_drift r130

theorem drift_kbijk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kbijk) = weighted q (features indices w) (coefficients .kbijk) := by
  check_drift r131

theorem drift_kccgg (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kccgg) = weighted q (features indices w) (coefficients .kccgg) := by
  check_drift r132

theorem drift_kccgj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kccgj) = weighted q (features indices w) (coefficients .kccgj) := by
  check_drift r133

theorem drift_kcchh (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kcchh) = weighted q (features indices w) (coefficients .kcchh) := by
  check_drift r134

theorem drift_kccii (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kccii) = weighted q (features indices w) (coefficients .kccii) := by
  check_drift r135

theorem drift_kccjj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kccjj) = weighted q (features indices w) (coefficients .kccjj) := by
  check_drift r136

theorem drift_kcckk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kcckk) = weighted q (features indices w) (coefficients .kcckk) := by
  check_drift r137

theorem drift_kcdgi (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kcdgi) = weighted q (features indices w) (coefficients .kcdgi) := by
  check_drift r138

theorem drift_kcdhk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kcdhk) = weighted q (features indices w) (coefficients .kcdhk) := by
  check_drift r139

end Cov

end
end Landau.Sharp.TriMoment
