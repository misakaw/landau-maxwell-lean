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

theorem drift_keeii (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .keeii) = weighted q (features indices w) (coefficients .keeii) := by
  check_drift r175

theorem drift_keejj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .keejj) = weighted q (features indices w) (coefficients .keejj) := by
  check_drift r176

theorem drift_keekk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .keekk) = weighted q (features indices w) (coefficients .keekk) := by
  check_drift r177

theorem drift_keggk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .keggk) = weighted q (features indices w) (coefficients .keggk) := by
  check_drift r178

theorem drift_keghi (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .keghi) = weighted q (features indices w) (coefficients .keghi) := by
  check_drift r179

theorem drift_kegjk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kegjk) = weighted q (features indices w) (coefficients .kegjk) := by
  check_drift r180

theorem drift_kehhk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kehhk) = weighted q (features indices w) (coefficients .kehhk) := by
  check_drift r181

theorem drift_kehij (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kehij) = weighted q (features indices w) (coefficients .kehij) := by
  check_drift r182

theorem drift_keiik (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .keiik) = weighted q (features indices w) (coefficients .keiik) := by
  check_drift r183

theorem drift_kejjk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kejjk) = weighted q (features indices w) (coefficients .kejjk) := by
  check_drift r184

theorem drift_kekkk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kekkk) = weighted q (features indices w) (coefficients .kekkk) := by
  check_drift r185

theorem drift_kgggg (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kgggg) = weighted q (features indices w) (coefficients .kgggg) := by
  check_drift r186

theorem drift_kgggj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kgggj) = weighted q (features indices w) (coefficients .kgggj) := by
  check_drift r187

theorem drift_kgghh (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kgghh) = weighted q (features indices w) (coefficients .kgghh) := by
  check_drift r188

theorem drift_kggii (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kggii) = weighted q (features indices w) (coefficients .kggii) := by
  check_drift r189

theorem drift_kggjj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kggjj) = weighted q (features indices w) (coefficients .kggjj) := by
  check_drift r190

theorem drift_kggkk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kggkk) = weighted q (features indices w) (coefficients .kggkk) := by
  check_drift r191

theorem drift_kghhj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kghhj) = weighted q (features indices w) (coefficients .kghhj) := by
  check_drift r192

theorem drift_kghik (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kghik) = weighted q (features indices w) (coefficients .kghik) := by
  check_drift r193

theorem drift_kgiij (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kgiij) = weighted q (features indices w) (coefficients .kgiij) := by
  check_drift r194

theorem drift_kgjjj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kgjjj) = weighted q (features indices w) (coefficients .kgjjj) := by
  check_drift r195

theorem drift_kgjkk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kgjkk) = weighted q (features indices w) (coefficients .kgjkk) := by
  check_drift r196

theorem drift_khhhh (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .khhhh) = weighted q (features indices w) (coefficients .khhhh) := by
  check_drift r197

theorem drift_khhii (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .khhii) = weighted q (features indices w) (coefficients .khhii) := by
  check_drift r198

theorem drift_khhjj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .khhjj) = weighted q (features indices w) (coefficients .khhjj) := by
  check_drift r199

theorem drift_khhkk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .khhkk) = weighted q (features indices w) (coefficients .khhkk) := by
  check_drift r200

theorem drift_khijk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .khijk) = weighted q (features indices w) (coefficients .khijk) := by
  check_drift r201

theorem drift_kiiii (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kiiii) = weighted q (features indices w) (coefficients .kiiii) := by
  check_drift r202

theorem drift_kiijj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kiijj) = weighted q (features indices w) (coefficients .kiijj) := by
  check_drift r203

theorem drift_kiikk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kiikk) = weighted q (features indices w) (coefficients .kiikk) := by
  check_drift r204

theorem drift_kjjjj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kjjjj) = weighted q (features indices w) (coefficients .kjjjj) := by
  check_drift r205

theorem drift_kjjkk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kjjkk) = weighted q (features indices w) (coefficients .kjjkk) := by
  check_drift r206

theorem drift_kkkkk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kkkkk) = weighted q (features indices w) (coefficients .kkkkk) := by
  check_drift r207

end Cov

end
end Landau.Sharp.TriMoment
