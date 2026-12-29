module
public import Sharp.March29Converge
public import Sharp.Intrinsic29Slopes
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Orientation

open March (Grid Fine)
open Intrinsic (exprel exp_sub)
variable {T h t M ε a b z r : ℝ} {F J : ℝ → ℝ}
    {g : Grid T} {n : ℕ} {G : ℕ → Grid T}

def charge (F J : ℝ → ℝ) (z M h : ℝ) :=
  |F h - F 0 * exprel (F 0*h)| * |z| + h * |J h| * M

theorem small_charge (hF : Continuous F) (hJ : Continuous J)
    (hf : F 0 < 0) (z M : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h ∈ Ico (0:ℝ) δ,
      |1+h*F h| ≤ 1 ∧ charge F J z M h ≤ ε := by
  have hx : Continuous exprel := continuous_iff_continuousAt.mpr fun t =>
    (Intrinsic.exprel_analytic t).continuousAt
  have hc : Continuous (charge F J z M) := by unfold charge; fun_prop
  have hb : Continuous (fun h => 1 + h*F h) := by fun_prop
  have hh : ∀ᶠ h in 𝓝 (0:ℝ),
      F h < 0 ∧ 0 < 1+h*F h ∧ charge F J z M h < ε :=
    ((hF.tendsto _).eventually (gt_mem_nhds hf)).and
      (((hb.tendsto _).eventually (lt_mem_nhds (by simp))).and
        ((hc.tendsto _).eventually (gt_mem_nhds (by simpa [charge] using he))))
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp hh
  refine ⟨δ,hδ,fun h hi => ?_⟩
  obtain ⟨hs,hu,hv⟩ := hb (y:=h) (by simpa [Real.dist_eq,abs_of_nonneg hi.1] using hi.2)
  rw [abs_of_pos hu]
  exact ⟨add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hi.1 hs.le),hv.le⟩

theorem scalar_local (ht : 0 ≤ t) (hh : 0 ≤ h) (hf : F 0 < 0)
    (hr : |r| ≤ M) (hj : |1+h*F h| ≤ 1)
    (ha : |a-Real.exp (F 0*t)*z| ≤ ε*t) (hc : charge F J z M h ≤ ε) :
    |((1+h*F h)*a+h^2*J h*r) - Real.exp (F 0*(t+h))*z| ≤ ε*(t+h) := by
  have hz : |Real.exp (F 0*t)*z| ≤ |z| := by
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg hf.le ht))
  have h₁ := (mul_le_of_le_one_left (abs_nonneg _) hj).trans ha
  have h₂ := mul_le_mul_of_nonneg_left hz (abs_nonneg (F h-F 0*exprel (F 0*h)))
  have h₃ := mul_le_mul_of_nonneg_left hr (mul_nonneg hh (abs_nonneg (J h)))
  have huv : (1+h*F h)*a+h^2*J h*r - Real.exp (F 0*(t+h))*z =
      (1+h*F h)*(a-Real.exp (F 0*t)*z) +
        h*((F h-F 0*exprel (F 0*h))*(Real.exp (F 0*t)*z) + h*J h*r) := by
    rw [mul_add (F 0) t h,Real.exp_add,show Real.exp (F 0*h) =
      F 0*h*exprel (F 0*h)+1 by rw [exp_sub]; ring]
    ring
  rw [huv,mul_add ε t h,mul_comm ε h]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact h₁
  rw [abs_mul,abs_of_nonneg hh]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (le_trans ?_ hc)) hh
  rw [abs_mul,abs_mul (h*J h),abs_mul h,abs_of_nonneg hh]
  exact add_le_add h₂ h₃

#print axioms scalar_local

end Orientation
end
end Landau.Sharp
