module
public import Sharp.TriEntropy28TaylorAngle
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Set Filter
open scoped Matrix
noncomputable section
set_option autoImplicit false
namespace TriEntropy
open TriBayes TriGauss AngleMix

def angularMeanPath (m b c : Point3) (β : ℝ) (t : ℝ) := angleMean m b c β t
def angularMeanVelocity (b c : Point3) (β : ℝ) (t : ℝ) := β • crossTest b c (β*t)
def angularMeanAcceleration (b c : Point3) (β : ℝ) (t : ℝ) := β • (-β • rotateTest b c (β*t))
def angularTestPath (H J : Point3) (α : ℝ) (t : ℝ) := crossTest H J (α*t)
def angularTestVelocity (H J : Point3) (α : ℝ) (t : ℝ) := -α • rotateTest H J (α*t)
def angularTestAcceleration (H J : Point3) (α : ℝ) (t : ℝ) := -α • (α • crossTest H J (α*t))

theorem angleMean_hasPointDeriv (m b c : Point3) (β θ : ℝ) :
    TriGauss.HasPointDerivAt (angularMeanPath m b c β) (angularMeanVelocity b c β θ) θ := by
  intro j
  have h := angleMean_hasDerivAt m b c β θ
  exact (hasDerivAt_pi.mp h) j

theorem angleMeanVelocity_hasPointDeriv (b c : Point3) (β θ : ℝ) :
    TriGauss.HasPointDerivAt (angularMeanVelocity b c β)
      (angularMeanAcceleration b c β θ) θ := by
  intro j
  have h := crossTest_hasDerivAt b c β θ
  have hj := (hasDerivAt_pi.mp h) j
  simpa [angularMeanVelocity, angularMeanAcceleration, Pi.smul_apply,
    smul_eq_mul, mul_assoc] using hj.const_mul β

theorem angleTest_hasPointDeriv (H J : Point3) (α θ : ℝ) :
    TriGauss.HasPointDerivAt (angularTestPath H J α) (angularTestVelocity H J α θ) θ := by
  intro j
  exact (hasDerivAt_pi.mp (crossTest_hasDerivAt H J α θ)) j

theorem angleTestVelocity_hasPointDeriv (H J : Point3) (α θ : ℝ) :
    TriGauss.HasPointDerivAt (angularTestVelocity H J α)
      (angularTestAcceleration H J α θ) θ := by
  intro j
  have h := rotateTest_hasDerivAt H J α θ
  have hj := (hasDerivAt_pi.mp h) j
  have hs := hj.const_mul (-α)
  simpa [angularTestVelocity, angularTestAcceleration, Pi.smul_apply,
    smul_eq_mul, mul_assoc] using hs

theorem anglePaths_caps {B : ℝ} (hB : 1 ≤ B) {m b c H J : Point3}
    (hm : VecCap B m) (hb : VecCap B b) (hc : VecCap B c)
    (hH : VecCap B H) (hJ : VecCap B J) {α β : ℝ}
    (hα : α ∈ Icc (0:ℝ) 1) (hβ : β ∈ Icc (0:ℝ) 1) :
    (∀ t, VecCap (3*B) (angularMeanPath m b c β t)) ∧
    (∀ t, VecCap (3*B) (angularMeanVelocity b c β t)) ∧
    (∀ t, VecCap (3*B) (angularMeanAcceleration b c β t)) ∧
    (∀ t, VecCap (3*B) (angularTestPath H J α t)) ∧
    (∀ t, VecCap (3*B) (angularTestVelocity H J α t)) ∧
    (∀ t, VecCap (3*B) (angularTestAcceleration H J α t)) := by
  have hβabs : |β| ≤ 1 := by rw [abs_of_nonneg hβ.1]; exact hβ.2
  have hαabs : |α| ≤ 1 := by rw [abs_of_nonneg hα.1]; exact hα.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t; exact angleMean_cap (by linarith) hm hb hc β t
  · intro t
    have hh := angleMeanDot_cap (by linarith) hb hc β t hβabs
    intro j
    have h := hh j
    simpa [angularMeanVelocity, Pi.smul_apply, smul_eq_mul] using
      (le_trans h (by linarith [hB]))
  · intro t
    have hr := rotateTest_cap (by linarith) hb hc (β*t)
    intro j
    change |β * (-β * rotateTest b c (β*t) j)| ≤ 3*B
    have h1 : |β| * |β| ≤ 1 := by nlinarith [hβabs, abs_nonneg β]
    have h2 := hr j
    have hmul : |β| * |β| * |rotateTest b c (β*t) j| ≤ 1*(2*B) :=
      mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
    rw [abs_mul, abs_mul, abs_neg]
    nlinarith [hB, hmul]
  · intro t j
    have hh := crossTest_cap (by linarith) hH hJ (α*t) j
    change |crossTest H J (α*t) j| ≤ 3*B
    nlinarith [hB, hh]
  · intro t
    have hr := rotateTest_cap (by linarith) hH hJ (α*t)
    intro j
    change |-α * rotateTest H J (α*t) j| ≤ 3*B
    rw [abs_mul, abs_neg]
    have hmul : |α| * |rotateTest H J (α*t) j| ≤ 1*(2*B) :=
      mul_le_mul hαabs (hr j) (abs_nonneg _) (by norm_num)
    nlinarith [hB, hmul]
  · intro t
    have hc' := crossTest_cap (by linarith) hH hJ (α*t)
    intro j
    change |-α * (α * crossTest H J (α*t) j)| ≤ 3*B
    have h1 : |α| * |α| ≤ 1 := by nlinarith [hαabs, abs_nonneg α]
    have h2 := hc' j
    have hmul : |α| * |α| * |crossTest H J (α*t) j| ≤ 1*(2*B) :=
      mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
    rw [abs_mul, abs_neg, abs_mul]
    nlinarith [hB, hmul]

end TriEntropy
end
end Landau.Sharp
