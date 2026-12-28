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

theorem drift_kajj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kajj) = weighted q (features indices w) (coefficients .kajj) := by
  check_drift r35

theorem drift_kakk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kakk) = weighted q (features indices w) (coefficients .kakk) := by
  check_drift r36

theorem drift_kbbg (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kbbg) = weighted q (features indices w) (coefficients .kbbg) := by
  check_drift r37

theorem drift_kbbj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kbbj) = weighted q (features indices w) (coefficients .kbbj) := by
  check_drift r38

theorem drift_kbck (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kbck) = weighted q (features indices w) (coefficients .kbck) := by
  check_drift r39

theorem drift_kbdh (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kbdh) = weighted q (features indices w) (coefficients .kbdh) := by
  check_drift r40

theorem drift_kbei (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kbei) = weighted q (features indices w) (coefficients .kbei) := by
  check_drift r41

theorem drift_kbgh (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kbgh) = weighted q (features indices w) (coefficients .kbgh) := by
  check_drift r42

theorem drift_kbhj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kbhj) = weighted q (features indices w) (coefficients .kbhj) := by
  check_drift r43

theorem drift_kbik (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kbik) = weighted q (features indices w) (coefficients .kbik) := by
  check_drift r44

theorem drift_kccg (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kccg) = weighted q (features indices w) (coefficients .kccg) := by
  check_drift r45

theorem drift_kccj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kccj) = weighted q (features indices w) (coefficients .kccj) := by
  check_drift r46

theorem drift_kcdi (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kcdi) = weighted q (features indices w) (coefficients .kcdi) := by
  check_drift r47

theorem drift_kceh (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kceh) = weighted q (features indices w) (coefficients .kceh) := by
  check_drift r48

theorem drift_kcgi (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kcgi) = weighted q (features indices w) (coefficients .kcgi) := by
  check_drift r49

theorem drift_kchk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kchk) = weighted q (features indices w) (coefficients .kchk) := by
  check_drift r50

theorem drift_kcij (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kcij) = weighted q (features indices w) (coefficients .kcij) := by
  check_drift r51

theorem drift_kddg (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kddg) = weighted q (features indices w) (coefficients .kddg) := by
  check_drift r52

theorem drift_kddj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kddj) = weighted q (features indices w) (coefficients .kddj) := by
  check_drift r53

theorem drift_kdek (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kdek) = weighted q (features indices w) (coefficients .kdek) := by
  check_drift r54

theorem drift_kdgg (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kdgg) = weighted q (features indices w) (coefficients .kdgg) := by
  check_drift r55

theorem drift_kdgj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kdgj) = weighted q (features indices w) (coefficients .kdgj) := by
  check_drift r56

theorem drift_kdhh (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kdhh) = weighted q (features indices w) (coefficients .kdhh) := by
  check_drift r57

theorem drift_kdii (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kdii) = weighted q (features indices w) (coefficients .kdii) := by
  check_drift r58

theorem drift_kdjj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kdjj) = weighted q (features indices w) (coefficients .kdjj) := by
  check_drift r59

theorem drift_kdkk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kdkk) = weighted q (features indices w) (coefficients .kdkk) := by
  check_drift r60

theorem drift_keeg (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .keeg) = weighted q (features indices w) (coefficients .keeg) := by
  check_drift r61

theorem drift_keej (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .keej) = weighted q (features indices w) (coefficients .keej) := by
  check_drift r62

theorem drift_kegk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kegk) = weighted q (features indices w) (coefficients .kegk) := by
  check_drift r63

theorem drift_kehi (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kehi) = weighted q (features indices w) (coefficients .kehi) := by
  check_drift r64

theorem drift_kejk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kejk) = weighted q (features indices w) (coefficients .kejk) := by
  check_drift r65

theorem drift_kggg (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kggg) = weighted q (features indices w) (coefficients .kggg) := by
  check_drift r66

theorem drift_kggj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kggj) = weighted q (features indices w) (coefficients .kggj) := by
  check_drift r67

theorem drift_kghh (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kghh) = weighted q (features indices w) (coefficients .kghh) := by
  check_drift r68

theorem drift_kgii (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kgii) = weighted q (features indices w) (coefficients .kgii) := by
  check_drift r69

end Cov

end
end Landau.Sharp.TriMoment
