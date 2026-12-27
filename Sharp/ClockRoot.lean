module
public import Sharp.FullMatrix
public import Landau.AtomScale
public import Mathlib.Analysis.SpecialFunctions.Sqrt
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


open Landau.Velocity.Atom

/-- A rescaled squared noise coefficient, including the rank-one case at x=0. -/
theorem clock_scaled_pos (hd : 2 ≤ d) (hs : Standard μ)
    (ha : 0 < a) (hr : 0 ≤ r) (i : Fin d) : 0 < scaledM μ r a i := by
  rcases hr.eq_or_lt with h|h
  · rw [← h,scaledM_zero]
    split
    · exact mul_pos ha (relaxationRate_pos hd)
    · rename_i hi
      exact (hs.diffusivity_nonneg hd i).lt_of_ne (Ne.symm hi)
  have hp := prescribed_strict hd hs (mul_pos h ha) i
  have he := width_scaledM μ hr a i
  exact pos_of_mul_pos_right (he.symm ▸ (mul_pos h hp) : 0 < width μ r i ^2 * scaledM μ r a i)
    (sq_nonneg _)

def clockRoot (μ : Measure (Space d)) (i : Fin d) (a x : ℝ) :=
  Real.sqrt (prescribed μ (a*x) i)

def clockRootD (μ : Measure (Space d)) (i : Fin d) (a x : ℝ) :=
  driftRate (prescribed μ (a*x)) (order d) i * x / (2 * clockRoot μ i a x)

theorem clockRoot_deriv (hd : 2 ≤ d) (hs : Standard μ) (i : Fin d)
    (ha : 0 < a) (hr : 0 ≤ r) :
    HasDerivAt (fun u => clockRoot μ i u r) (clockRootD μ i a r) a := by
  rcases hr.eq_or_lt with h|h
  · simpa only [← h,clockRootD,clockRoot,mul_zero,zero_div] using
      (hasDerivAt_const a (Real.sqrt (prescribed μ 0 i)))
  have he := (prescribed_derivative μ i (a*r)).comp a ((hasDerivAt_id' a).mul_const r)
  simpa only [Function.comp_def,one_mul,clockRootD,clockRoot] using
    he.sqrt (prescribed_strict hd hs (mul_pos ha h) i).ne'

theorem clockRootD_rescale (μ : Measure (Space d)) (i : Fin d)
    (a : ℝ) (hr : 0 ≤ r) :
    clockRootD μ i a r =
      driftRate (prescribed μ (a*r)) (order d) i *
        (if diffusivity μ i = 0 then Real.sqrt r else r) /
          (2 * Real.sqrt (scaledM μ r a i)) := by
  unfold clockRootD clockRoot
  by_cases hi : diffusivity μ i = 0
  · rw [ite_eq_left hi]
    rcases hr.eq_or_lt with h|h
    · simp only [← h,Real.sqrt_zero,mul_zero,zero_div]
    have he := width_sqrt μ h a i
    rw [width,ite_eq_left hi] at he
    have he' : Real.sqrt (prescribed μ (a*r) i) =
        Real.sqrt r * Real.sqrt (scaledM μ r a i) := by
      apply mul_left_cancel₀ (Real.sqrt_pos.mpr h).ne'
      rw [← mul_assoc,Real.mul_self_sqrt hr,mul_comm a r,← he]
    rw [he',← mul_assoc, mul_right_comm (2:ℝ)]
    have he'' (c y : ℝ) : c*r/(y*Real.sqrt r) = c*Real.sqrt r/y := by
      rw [show c*r = c*Real.sqrt r*Real.sqrt r by rw [mul_assoc,Real.mul_self_sqrt hr] ]
      exact mul_div_mul_right _ _ (Real.sqrt_pos.mpr h).ne'
    exact he'' _ _
  · simp only [hi,scaledM,ite_false,mul_comm a r]

def clockStrip := Ioi (0:ℝ) ×ˢ Icc (0:ℝ) 1

theorem clockRootD_cont (hd : 2 ≤ d) (hs : Standard μ) (i : Fin d) :
    ContinuousOn (fun z : ℝ × ℝ => clockRootD μ i z.1 z.2) clockStrip := by
  have hh : Continuous (fun z : ℝ × ℝ => if diffusivity μ i = 0 then Real.sqrt z.2 else z.2) := by
    by_cases hi : diffusivity μ i = 0 <;> simp only [hi,↓reduceIte] <;> fun_prop
  have hM : Continuous (fun z : ℝ × ℝ => Real.sqrt (scaledM μ z.2 z.1 i)) :=
    ((scaledM_cont μ i).comp (continuous_snd.prodMk continuous_fst)).sqrt
  have hd' : Continuous (fun z : ℝ × ℝ =>
      driftRate (prescribed μ (z.1*z.2)) (order d) i) := by
    unfold driftRate prescribed thermalFactor
    fun_prop
  refine ContinuousOn.congr (((hd'.mul hh).continuousOn).div
    ((continuous_const (y := (2:ℝ))).mul hM).continuousOn ?_) ?_
  · intro z hz
    exact mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr
      (clock_scaled_pos hd hs hz.1 hz.2.1 i)).ne'
  · exact fun z hz => clockRootD_rescale μ i z.1 hz.2.1

#print axioms clockRootD_cont
#print axioms clockRoot_deriv

end
end Landau.Sharp
