module
public import Sharp.ChordModes
public import Sharp.ChordMargin
public import Sharp.AxisFlow
public import Sharp.TagHeat27
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Chord

variable {δ β : ℝ}

def spanCoeff (d : ℕ) (δ β t : ℝ) := (β-δ)*thermalFactor d t

theorem width_sub (d : ℕ) (δ β t : ℝ) :
    bandClock d β t - bandClock d δ t =
      (β-δ)*((Real.exp (-2*t)-thermalFactor d t)/(1+2/order d)) := by
  unfold bandClock fisherClock
  ring

theorem width_sub_pos (hd : 2 ≤ d) (hδ : δ < β) (ht : 0 < t) :
    0 < bandClock d β t - bandClock d δ t := by
  have := order_pos hd
  have he : thermalFactor d t < Real.exp (-2*t) := by
    unfold thermalFactor
    exact Real.exp_lt_exp.mpr (by nlinarith [relaxationRate_ge_four hd])
  rw [width_sub]
  exact mul_pos (sub_pos.mpr hδ) (div_pos (sub_pos.mpr he) (by positivity))

theorem span_ode (hd : 2 ≤ d) (δ β t : ℝ) :
    HasDerivAt (fun x => bandClock d β x - bandClock d δ x)
      (2*spanCoeff d δ β t - 2*(bandClock d β t - bandClock d δ t)) t := by
  apply ((bandClock_hasDerivAt hd (δ := β) t).sub
    (bandClock_hasDerivAt hd (δ := δ) t)).congr_deriv
  unfold spanCoeff
  ring

theorem standard_band [NeZero d] (hd : 2 ≤ d) (hs : Standard μ)
    (hδ : MinDiffusion μ δ) (hβ : δ < β) (htop : β ≤ 2)
    (hu : ∀ i, diffusivity μ i ≤ β) (ht : 0 < t) (i : Fin d) :
    Band (prescribed μ) (lowerCoeff d δ) (spanCoeff d δ β) t
      (bandClock d δ t) (bandClock d β t-bandClock d δ t) i (meanWidth μ t i) := by
  have hb (s : ℝ) (_ : 0 ≤ s) (j : Fin d) :
      prescribed μ s j ≤ lowerCoeff d δ s + spanCoeff d δ β s := by
    unfold prescribed lowerCoeff spanCoeff
    linarith only [mul_le_mul_of_nonneg_right (hu j) (thermalFactor_pos d s).le]
  refine ⟨hd,ht,bandClock_pos_of_pos hd hδ.1 hδ.2.1 ht,width_sub_pos hd hβ ht,
    ?_,?_,?_,hb,?_,?_,?_,mean_energy_limit hd hs ht i⟩
  · intro s hs'
    refine ⟨lowerCoeff_nonneg hd hδ.1 hs',?_⟩
    unfold lowerCoeff
    linarith only [mul_nonneg (sub_nonneg.mpr hδ.2.1) (thermalFactor_pos d s).le]
  · intro s hs'
    unfold spanCoeff
    have hv := sub_pos.mpr hβ
    exact ⟨mul_nonneg hv.le (thermalFactor_pos _ _).le,
      (mul_le_of_le_one_right hv.le (thermalFactor_le hd hs')).trans
        (by linarith only [htop,hδ.1])⟩
  · intro s _ j
    unfold lowerCoeff prescribed
    linarith only [mul_le_mul_of_nonneg_right (hδ.2.2 j) (thermalFactor_pos d s).le]
  · intro s hs' j
    apply (hb s hs' j).trans
    unfold lowerCoeff spanCoeff
    linarith only [mul_le_mul_of_nonneg_right htop (thermalFactor_pos d s).le,
      thermalFactor_le hd hs']
  · refine integrated_limit ht (show (0:ℝ) < 2 by norm_num) ?_
      (bandClock_zero d δ) (fun s => ?_)
    · unfold lowerCoeff thermalFactor
      fun_prop
    apply (bandClock_hasDerivAt hd (δ := δ) s).congr_deriv
    unfold lowerCoeff
    ring
  refine integrated_limit ht (show (0:ℝ) < 2 by norm_num) ?_ ?_ (span_ode hd δ β)
  · unfold spanCoeff thermalFactor
    fun_prop
  simp only [bandClock_zero,sub_zero]

#print axioms standard_band

end Chord

end
end Landau.Sharp
