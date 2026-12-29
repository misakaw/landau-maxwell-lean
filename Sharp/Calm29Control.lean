module
public import Sharp.Rill29Path
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Calm
variable {d : ℕ}

variable {t C M : ℝ} {f g : ℝ → ℝ}

theorem up (ht : 0 ≤ t) (hf : f 0 = 0)
    (hg : ∀ u ∈ Icc (0:ℝ) t, HasDerivAt f (g u) u)
    (he : ∀ u ∈ Icc (0:ℝ) t, 8/9*g u ≤ M+6*C*u^5) :
    8/9*f t ≤ M*t+C*t^6 := by
  let F := fun u => M*u+C*u^6-8/9*f u
  have hd : ∀ u ∈ Icc (0:ℝ) t, HasDerivAt F (M+6*C*u^5-8/9*g u) u := by
    intro u hu
    convert (((hasDerivAt_id' u).const_mul M).add
      (((hasDerivAt_id' u).pow 6).const_mul C)).sub ((hg u hu).const_mul (8/9)) using 1
    norm_num
    ring
  have hm : MonotoneOn F (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact fun u hu => (hd u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt
    intro u hu
    rw [(hd u (interior_subset hu)).deriv]
    exact sub_nonneg.mpr (he u (interior_subset hu))
  have hv := hm (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  simpa [F,hf] using hv

theorem control (ht : 0 ≤ t) (ht' : t ≤ 1/9) (hC : 0 ≤ C) (hf : f 0 = 0)
    (hg : ∀ u ∈ Icc (0:ℝ) t, HasDerivAt f (g u) u)
    (he : ∀ u ∈ Icc (0:ℝ) t, 8/9*|g u| ≤ |f u|+6*C*u^5) :
    |f t| ≤ 9/7*C*t^6 ∧ |g t| ≤ 7*C*t^5 := by
  have hct : ContinuousOn (fun u => |f u|) (Icc 0 t) :=
    fun u hu => (hg u hu).continuousAt.abs.continuousWithinAt
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr ht) hct
  have hsub : Icc (0:ℝ) s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
  have hgem : ∀ u ∈ Icc (0:ℝ) s, 8/9*|g u| ≤ |f s|+6*C*u^5 := by
    intro u hu
    exact (he u (hsub hu)).trans (add_le_add_left (hm (hsub hu)) _)
  have hh : 8/9*|f s| ≤ |f s| *s+C*s^6 := by
    rcases le_total 0 (f s) with h|h
    · rw [abs_of_nonneg h]
      have ha := up (M:=|f s|) (C:=C) hs.1 hf (fun u hu => hg u (hsub hu))
        (fun u hu => le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
          (hgem u hu))
      rwa [abs_of_nonneg h] at ha
    have hb := up (f:=fun u => -f u) (g:=fun u => -g u) (M:=|f s|) (C:=C)
      hs.1 (by simp [hf]) (fun u hu => (hg u (hsub hu)).neg)
      (fun u hu => le_trans (mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num))
        (hgem u hu))
    simpa only [abs_of_nonpos h] using hb
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 6) hC
  have hj := mul_le_mul_of_nonneg_left (hs.2.trans ht') (abs_nonneg (f s))
  have htot : |f t| ≤ 9/7*C*t^6 := by
    refine le_trans (hm (right_mem_Icc.mpr ht)) ?_
    change |f s| ≤ _
    linarith only [hh,hp,hj]
  refine ⟨htot,?_⟩
  have hl := mul_le_mul_of_nonneg_left ht' (show 0 ≤ C*t^5 by positivity)
  linarith only [he t (right_mem_Icc.mpr ht),htot,hl,show 0 ≤ C*t^5 by positivity]

#print axioms control

end Calm
end
end Landau.Sharp
