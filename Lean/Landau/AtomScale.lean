module

public import Landau.WalkContinuous
public import Mathlib.Analysis.Calculus.DSlope

@[expose] public section

/-!
# The spatial scaling at an atom

In a principal frame the exceptional direction, if present, is characterized
by a zero initial diffusivity. A divided difference continuously extends
the rescaled axial coefficient through time zero.
-/

namespace Landau.Velocity.Atom
open MeasureTheory Set Filter Topology Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h t : ℝ}


def width (μ : Measure (Space d)) (h : ℝ) (i : Fin d) :=
  if diffusivity μ i = 0 then h else Real.sqrt h

def driftScale (μ : Measure (Space d)) (h : ℝ) (i : Fin d) :=
  if diffusivity μ i = 0 then (1:ℝ) else Real.sqrt h

def stretch (μ : Measure (Space d)) (h : ℝ) (x : Space d) : Space d :=
  fun i => width μ h i * x i

def fromAtom (μ : Measure (Space d)) (z : Space d) (h : ℝ) (x : Space d) :=
  z + stretch μ h x

def scaledM (μ : Measure (Space d)) (h t : ℝ) (i : Fin d) :=
  if diffusivity μ i = 0 then
    t * dslope (fun u => prescribed μ u i) 0 (h*t)
  else prescribed μ (h*t) i

theorem width_pos (μ : Measure (Space d)) (hh : 0 < h) (i : Fin d) : 0 < width μ h i := by
  unfold width
  split <;> positivity

@[simp] theorem width_zero (μ : Measure (Space d)) (i : Fin d) : width μ 0 i = 0 := by
  simp [width]

theorem width_drift (μ : Measure (Space d)) (hh : 0 ≤ h) (i : Fin d) :
    width μ h i * driftScale μ h i = h := by
  unfold width driftScale
  split
  · simp
  · exact Real.mul_self_sqrt hh

@[fun_prop] theorem width_cont (μ : Measure (Space d)) (i : Fin d) :
    Continuous (fun h => width μ h i) := by
  by_cases hi : diffusivity μ i = 0 <;> simp only [width,hi,↓reduceIte] <;> fun_prop

@[fun_prop] theorem driftScale_cont (μ : Measure (Space d)) (i : Fin d) :
    Continuous (fun h => driftScale μ h i) := by
  by_cases hi : diffusivity μ i = 0 <;> simp only [driftScale,hi,↓reduceIte] <;> fun_prop

theorem divided_cont (μ : Measure (Space d)) (i : Fin d) :
    Continuous (dslope (fun u => prescribed μ u i) 0) := by
  rw [continuous_iff_continuousAt]
  intro u
  rcases eq_or_ne u 0 with rfl|hu
  · exact continuousAt_dslope_same.mpr (prescribed_derivative _ _ _).differentiableAt
  exact (continuousAt_dslope_of_ne hu).mpr (prescribed_cont _ _).continuousAt

@[fun_prop] theorem scaledM_cont (μ : Measure (Space d)) (i : Fin d) :
    Continuous (fun w : ℝ × ℝ => scaledM μ w.1 w.2 i) := by
  by_cases hi : diffusivity μ i = 0
  · simp only [scaledM,hi,ite_true]
    exact continuous_snd.mul ((divided_cont _ _).comp (continuous_fst.mul continuous_snd))
  · simp only [scaledM,hi,ite_false]
    exact (prescribed_cont _ _).comp (continuous_fst.mul continuous_snd)

theorem scaledM_zero (μ : Measure (Space d)) (t : ℝ) (i : Fin d) :
    scaledM μ 0 t i = if diffusivity μ i = 0 then t*relaxationRate d else diffusivity μ i := by
  simp only [scaledM,zero_mul,dslope_same,(prescribed_derivative μ i 0).deriv,prescribed_zero]
  split
  · rename_i hi
    unfold driftRate relaxationRate
    rw [hi]
    ring
  · rfl

theorem width_scaledM (μ : Measure (Space d)) (hh : 0 ≤ h) (t : ℝ) (i : Fin d) :
    width μ h i ^ 2 * scaledM μ h t i = h * prescribed μ (h*t) i := by
  unfold width scaledM
  split
  · rename_i hi
    have he := sub_smul_dslope (fun u => prescribed μ u i) 0 (h*t)
    rw [sub_zero,smul_eq_mul,prescribed_zero,hi,sub_zero] at he
    rw [← he]
    ring
  · rw [Real.sq_sqrt hh]

theorem width_sqrt (μ : Measure (Space d)) (hh : 0 < h) (t : ℝ) (i : Fin d) :
    width μ h i * Real.sqrt (scaledM μ h t i) =
      Real.sqrt h * Real.sqrt (prescribed μ (h*t) i) := by
  rw [← Real.sqrt_mul hh.le,← width_scaledM μ hh.le,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (width_pos μ hh i).le]

@[fun_prop] theorem stretch_smooth (μ : Measure (Space d)) (h : ℝ) :
    ContDiff ℝ ∞ (stretch μ h) := by unfold stretch; fun_prop

@[fun_prop] theorem fromAtom_smooth (μ : Measure (Space d)) (z : Space d) (h : ℝ) :
    ContDiff ℝ ∞ (fromAtom μ z h) := contDiff_const.add (stretch_smooth _ _)

@[simp] theorem stretch_zero (μ : Measure (Space d)) (h : ℝ) : stretch μ h 0 = 0 := by
  ext
  simp [stretch]

@[simp] theorem fromAtom_zero (μ : Measure (Space d)) (z : Space d) (h : ℝ) :
    fromAtom μ z h 0 = z := by simp [fromAtom]

end
end Landau.Velocity.Atom
