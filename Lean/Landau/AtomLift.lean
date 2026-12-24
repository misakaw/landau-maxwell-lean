module

public import Landau.AtomFamily

@[expose] public section

/-! Exact conjugacy of the physical step and the rescaled step. -/

namespace Landau.Velocity.Atom
open MeasureTheory Set Filter Topology Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h t : ℝ}


def Compatible (μ : Measure (Space d)) (z : Space d) : Prop :=
  ∀ i j : Fin d, i ≠ j → diffusivity μ j = 0 → z i = 0 ∧ diffusivity μ i ≠ 0

theorem stretch_add (μ : Measure (Space d)) (h : ℝ) (x y : Space d) :
    stretch μ h (x+y) = stretch μ h x + stretch μ h y := by
  ext
  simp [stretch,mul_add]

theorem stretch_sub (μ : Measure (Space d)) (h : ℝ) (x y : Space d) :
    stretch μ h (x-y) = stretch μ h x - stretch μ h y := by
  ext
  simp [stretch,mul_sub]

theorem stretch_smul (μ : Measure (Space d)) (h a : ℝ) (x : Space d) :
    stretch μ h (a • x) = a • stretch μ h x := by
  ext
  simp only [stretch,Pi.smul_apply,smul_eq_mul]
  ring

theorem stretch_basis (μ : Measure (Space d)) (h a : ℝ) (i : Fin d) :
    stretch μ h (a • e i) = (width μ h i * a) • e i := by
  ext j
  by_cases hij : i = j
  · subst j
    simp [stretch,e]
  · simp [stretch,e,hij]

theorem stretch_drift (μ : Measure (Space d)) (z : Space d) (hh : 0 ≤ h) (x : Space d) :
    stretch μ h (scaledDrift μ z h x) = h • ((-2:ℝ) • fromAtom μ z h x) := by
  ext i
  simp only [stretch,scaledDrift,fromAtom,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
  linear_combination -2*z i * width_drift μ hh i

theorem Compatible.axial_eq (hz : Compatible μ z) (hh : 0 ≤ h) {i j : Fin d}
    (hij : i ≠ j) (x : Space d) :
    width μ h j * axial μ z h i j x = Real.sqrt h * fromAtom μ z h x i := by
  by_cases hj : diffusivity μ j = 0
  · obtain ⟨h₁,h₂⟩ := hz _ _ hij hj
    simp only [width,axial,hj,h₁,h₂,ite_true,ite_false,fromAtom,stretch,Pi.add_apply,zero_add]
    rw [← mul_assoc,Real.mul_self_sqrt hh]
  simp only [width,axial,hj,ite_false]

theorem Compatible.spin_eq (hz : Compatible μ z) (hh : 0 ≤ h) (i j : Fin d) (x : Space d) :
    stretch μ h (scaledSpin μ z h i j x) = Real.sqrt h • spinVec i j (fromAtom μ z h x) := by
  rcases eq_or_ne i j with rfl|hij
  · simp [scaledSpin,spinVec]
  rw [scaledSpin,stretch_sub,stretch_basis,stretch_basis,hz.axial_eq hh hij,
    hz.axial_eq hh hij.symm,spinVec,smul_sub,smul_smul,smul_smul]

theorem Compatible.noise_eq (hz : Compatible μ z) (hh : 0 < h) (a : Channel d)
    (t : ℝ) (x : Space d) :
    stretch μ h (scaledNoise μ z h a t x) =
      Real.sqrt h • maxwellNoise (prescribed μ) a (h*t) (fromAtom μ z h x) := by
  rcases a with i|⟨i,j⟩
  · rw [scaledNoise,stretch_basis,maxwellNoise,smul_smul,
      mul_left_comm (width μ h i),width_sqrt μ hh t i,mul_left_comm]
  · rw [scaledNoise,stretch_smul,hz.spin_eq hh.le,maxwellNoise,smul_comm]

abbrev physical (μ : Measure (Space d)) := maxwellSystem (prescribed μ) (prescribed_cont μ)

theorem Compatible.step_eq (hz : Compatible μ z) (hh : 0 < h) (δ : ℝ) (k : ℕ) (a : Walk.Event d)
    (x : Space d) :
    fromAtom μ z h ((localSystem μ z h).step δ k a x) =
      (physical μ).step (h*δ) k a (fromAtom μ z h x) := by
  change fromAtom μ z h (move δ x (scaledDrift μ z h x) (scaledNoise μ z h a.1 (k*δ) x) a.2) =
    move (h*δ) (fromAtom μ z h x) ((-2:ℝ) • fromAtom μ z h x)
      (maxwellNoise (prescribed μ) a.1 (k*(h*δ)) (fromAtom μ z h x)) a.2
  conv_lhs => rw [fromAtom]
  rw [move,move,Real.sqrt_mul hh.le,mul_left_comm (k:ℝ) h δ]
  split <;> simp only [stretch_sub,stretch_add,stretch_smul,stretch_drift _ _ hh.le,
    hz.noise_eq hh,smul_smul,← mul_assoc δ h (-2:ℝ),mul_comm δ h,mul_comm (Real.sqrt δ) (Real.sqrt h)]
  all_goals unfold fromAtom; abel

end
end Landau.Velocity.Atom
