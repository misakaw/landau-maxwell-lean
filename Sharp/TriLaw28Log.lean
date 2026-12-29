module
public import Sharp.TriLaw28Uniform
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Atom MeasureTheory Set Filter Topology
open scoped Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace TriLaw

/-- The physical tagged characteristic has the logarithmic Euler expansion
uniformly over compact Fourier sets, with no extra condition on the standard
initial measure. -/
theorem actual_log_uniform {μ : Measure Point} (hμ : Standard μ) (X : Point)
    (T : ℝ) {S : Set Point} (hS : IsCompact S) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Icc (0:ℝ) T, ∀ h ∈ Ico (0:ℝ) r,
      t + (-2*Real.log (1-h)) ≤ T → ∀ k ∈ S,
        ‖characteristic μ X k (t + (-2*Real.log (1-h))) -
          characteristic μ X k t - (h:ℂ)*(2*generator μ X k t)‖ ≤ h*ε := by
  by_cases hT : 0 ≤ T
  · obtain ⟨C,hC0,hC⟩ := actual_generator_uniform_bound (μ:=μ) hμ X (T:=T) hT hS
    obtain ⟨η,hη,hEuler⟩ := actual_euler_uniform (μ:=μ) hμ X (T:=T) hS
      (by positivity : 0 < ε/6)
    let lag : ℝ → ℝ := fun h => -2*Real.log (1-h)
    have hinner : HasDerivAt (fun h : ℝ => 1-h) (-1) 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).const_sub (1:ℝ)
    have hlog : HasDerivAt (fun h : ℝ => Real.log (1-h)) (-1) 0 := by
      simpa using hinner.log (by norm_num)
    have hlag : HasDerivAt lag 2 0 := by
      simpa [lag] using hlog.const_mul (-2)
    have hratio : Tendsto (fun h : ℝ => lag h / h) (𝓝[>] (0:ℝ)) (𝓝 (2:ℝ)) := by
      simpa [lag,smul_eq_mul,div_eq_mul_inv,mul_comm] using
        hlag.tendsto_slope_zero_right
    let δ : ℝ := min 1 (ε/(2*(C+1)))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨δnear,hδnear,hnear⟩ :=
      (Metric.tendsto_nhdsWithin_nhds.mp hratio) δ hδ
    let r : ℝ := min 1 (min (η/3) δnear)
    have hr : 0 < r := by dsimp [r]; positivity
    refine ⟨r,hr,?_⟩
    intro t ht h hh hend k hk
    by_cases hzero : h = 0
    · subst h
      simp [Real.log_one]
    · have hpos : 0 < h := lt_of_le_of_ne hh.1 (Ne.symm hzero)
      have hrη : r ≤ η/3 := by
        dsimp [r]
        exact le_trans (min_le_right _ _) (min_le_left _ _)
      have hrδ : r ≤ δnear := by
        dsimp [r]
        exact le_trans (min_le_right _ _) (min_le_right _ _)
      have hsmall : h < δnear := hh.2.trans_le hrδ
      have hratioClose : dist (lag h/h) 2 < δ :=
        hnear (Set.mem_Ioi.mpr hpos) (by
          simpa [Real.dist_eq, abs_of_pos hpos] using hsmall)
      have habs : |lag h/h-2| < δ := by simpa [Real.dist_eq] using hratioClose
      have hδ1 : δ ≤ 1 := by dsimp [δ]; exact min_le_left _ _
      have hq3 : lag h/h < 3 := by
        have hq := (abs_lt.mp habs).2
        linarith
      have hq0 : 0 < lag h/h := by
        have hq := (abs_lt.mp habs).1
        linarith
      have hlagEq : lag h = h*(lag h/h) := by
        field_simp [ne_of_gt hpos]
      have hlagPos : 0 < lag h := by rw [hlagEq]; positivity
      have hlagSmall : lag h < η := by
        calc
          lag h = h*(lag h/h) := hlagEq
          _ < h*3 := mul_lt_mul_of_pos_left hq3 hpos
          _ ≤ η := by nlinarith [hh.2,hrη]
      have hlagLe : lag h ≤ 3*h := by
        rw [hlagEq]
        nlinarith [mul_lt_mul_of_pos_left hq3 hpos]
      have heuler := hEuler t (lag h) k ht hlagPos hlagSmall hend hk
      have hdiff : abs (lag h-2*h) ≤ h*δ := by
        have hfactor : lag h-2*h = h*(lag h/h-2) := by
          rw [hlagEq]
          field_simp [ne_of_gt hpos]
        rw [hfactor,abs_mul,abs_of_pos hpos]
        exact mul_le_mul_of_nonneg_left habs.le (le_of_lt hpos)
      have hscaled : ‖((lag h-2*h:ℝ):ℂ)*generator μ X k t‖ ≤ h*δ*C := by
        rw [norm_mul,Complex.norm_real]
        calc
          abs (lag h-2*h)*‖generator μ X k t‖ ≤ h*δ*‖generator μ X k t‖ :=
            mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)
          _ ≤ h*δ*C := mul_le_mul_of_nonneg_left (hC t ht k hk)
            (by positivity)
      have hδeps : δ*C ≤ ε/2 := by
        have hδ' : δ ≤ ε/(2*(C+1)) := by dsimp [δ]; exact min_le_right _ _
        have hden : 0 < 2*(C+1) := by positivity
        have hmul : ε*C ≤ (ε/2)*(2*(C+1)) := by nlinarith [hε,hC0]
        calc
          δ*C ≤ ε/(2*(C+1))*C := mul_le_mul_of_nonneg_right hδ' hC0
          _ = (ε*C)/(2*(C+1)) := by ring
          _ ≤ ε/2 := (div_le_iff₀ hden).2 hmul
      have hEulerHalf : (ε/6)*lag h ≤ (ε/2)*h := by
        calc
          (ε/6)*lag h ≤ (ε/6)*(3*h) := mul_le_mul_of_nonneg_left hlagLe (by positivity)
          _ = (ε/2)*h := by ring
      have hscaledHalf : h*δ*C ≤ (ε/2)*h := by
        calc
          h*δ*C = h*(δ*C) := by ring
          _ ≤ h*(ε/2) := mul_le_mul_of_nonneg_left hδeps (le_of_lt hpos)
          _ = (ε/2)*h := by ring
      have hrewrite : characteristic μ X k (t+lag h)-characteristic μ X k t-
          (h:ℂ)*(2*generator μ X k t) =
          (characteristic μ X k (t+lag h)-characteristic μ X k t-
            (lag h:ℂ)*generator μ X k t) +
            ((lag h-2*h:ℝ):ℂ)*generator μ X k t := by
        push_cast
        ring
      rw [hrewrite]
      calc
        ‖characteristic μ X k (t+lag h)-characteristic μ X k t-
            (lag h:ℂ)*generator μ X k t +
            ((lag h-2*h:ℝ):ℂ)*generator μ X k t‖ ≤ _ := norm_add_le _ _
        _ ≤ (ε/2)*h+(ε/2)*h := add_le_add (heuler.trans hEulerHalf) (hscaled.trans hscaledHalf)
        _ = h*ε := by ring
  · refine ⟨1,by norm_num,?_⟩
    intro t ht h hh hend k hk
    rcases ht with ⟨ht0,htT⟩
    exfalso
    linarith

end TriLaw
end
end Landau.Sharp
