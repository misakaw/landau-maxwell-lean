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

theorem drift_kcdij (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kcdij) = weighted q (features indices w) (coefficients .kcdij) := by
  check_drift r140

theorem drift_kcegh (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kcegh) = weighted q (features indices w) (coefficients .kcegh) := by
  check_drift r141

theorem drift_kcehj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kcehj) = weighted q (features indices w) (coefficients .kcehj) := by
  check_drift r142

theorem drift_kceik (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kceik) = weighted q (features indices w) (coefficients .kceik) := by
  check_drift r143

theorem drift_kcggi (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kcggi) = weighted q (features indices w) (coefficients .kcggi) := by
  check_drift r144

theorem drift_kcghk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kcghk) = weighted q (features indices w) (coefficients .kcghk) := by
  check_drift r145

theorem drift_kcgij (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kcgij) = weighted q (features indices w) (coefficients .kcgij) := by
  check_drift r146

theorem drift_kchhi (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kchhi) = weighted q (features indices w) (coefficients .kchhi) := by
  check_drift r147

theorem drift_kchjk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kchjk) = weighted q (features indices w) (coefficients .kchjk) := by
  check_drift r148

theorem drift_kciii (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kciii) = weighted q (features indices w) (coefficients .kciii) := by
  check_drift r149

theorem drift_kcijj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kcijj) = weighted q (features indices w) (coefficients .kcijj) := by
  check_drift r150

theorem drift_kcikk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kcikk) = weighted q (features indices w) (coefficients .kcikk) := by
  check_drift r151

theorem drift_kddgg (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kddgg) = weighted q (features indices w) (coefficients .kddgg) := by
  check_drift r152

theorem drift_kddgj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kddgj) = weighted q (features indices w) (coefficients .kddgj) := by
  check_drift r153

theorem drift_kddhh (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kddhh) = weighted q (features indices w) (coefficients .kddhh) := by
  check_drift r154

theorem drift_kddii (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kddii) = weighted q (features indices w) (coefficients .kddii) := by
  check_drift r155

theorem drift_kddjj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kddjj) = weighted q (features indices w) (coefficients .kddjj) := by
  check_drift r156

theorem drift_kddkk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kddkk) = weighted q (features indices w) (coefficients .kddkk) := by
  check_drift r157

theorem drift_kdegk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kdegk) = weighted q (features indices w) (coefficients .kdegk) := by
  check_drift r158

theorem drift_kdehi (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kdehi) = weighted q (features indices w) (coefficients .kdehi) := by
  check_drift r159

theorem drift_kdejk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kdejk) = weighted q (features indices w) (coefficients .kdejk) := by
  check_drift r160

theorem drift_kdggg (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kdggg) = weighted q (features indices w) (coefficients .kdggg) := by
  check_drift r161

theorem drift_kdggj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kdggj) = weighted q (features indices w) (coefficients .kdggj) := by
  check_drift r162

theorem drift_kdghh (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kdghh) = weighted q (features indices w) (coefficients .kdghh) := by
  check_drift r163

theorem drift_kdgii (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kdgii) = weighted q (features indices w) (coefficients .kdgii) := by
  check_drift r164

theorem drift_kdgjj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kdgjj) = weighted q (features indices w) (coefficients .kdgjj) := by
  check_drift r165

theorem drift_kdgkk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kdgkk) = weighted q (features indices w) (coefficients .kdgkk) := by
  check_drift r166

theorem drift_kdhhj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kdhhj) = weighted q (features indices w) (coefficients .kdhhj) := by
  check_drift r167

theorem drift_kdhik (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kdhik) = weighted q (features indices w) (coefficients .kdhik) := by
  check_drift r168

theorem drift_kdiij (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kdiij) = weighted q (features indices w) (coefficients .kdiij) := by
  check_drift r169

theorem drift_kdjjj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kdjjj) = weighted q (features indices w) (coefficients .kdjjj) := by
  check_drift r170

theorem drift_kdjkk (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .kdjkk) = weighted q (features indices w) (coefficients .kdjkk) := by
  check_drift r171

theorem drift_keegg (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .keegg) = weighted q (features indices w) (coefficients .keegg) := by
  check_drift r172

theorem drift_keegj (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .keegj) = weighted q (features indices w) (coefficients .keegj) := by
  check_drift r173

theorem drift_keehh (q : ℝ) (w : Vars) :
    generator .covariance q w (indices .keehh) = weighted q (features indices w) (coefficients .keehh) := by
  check_drift r174

end Cov

end
end Landau.Sharp.TriMoment
