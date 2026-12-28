module
public import Sharp.Mask28Drop
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

theorem match_star (hd : 2 ≤ d) (k : Fin d) (M : Space d)
    (hi : ∀ {n} {f : Scalar d}, Poly n f → Integrable f μ)
    (hrot : ∀ i j, i ≠ j → i ≠ k → j ≠ k → ∀ {n} {f : Scalar d}, Poly n f →
      (∫ x, rot i j f x ∂μ) = 0) : Matches (star k) M μ := by
  intro n f hf
  have ha (i j : Fin d) : Mean μ 0 (fun x => (off i j-star k i j)*crossed i j f x) := by
    by_cases h : i=k ∨ j=k
    · simp only [star,ite_eq_left h,sub_self,zero_mul]
      exact ⟨integrable_zero _ _ _,integral_zero _ _⟩
    by_cases he : i=j
    · subst j
      simp only [off_diag,star_diag,sub_self,zero_mul]
      exact ⟨integrable_zero _ _ _,integral_zero _ _⟩
    have h₀ := (hf.deriv_coord j).2 i
    have hy : Mean μ 0 (crossed i j f) :=
      ⟨hi (h₀.spin i j), hrot i j he (not_or.mp h).1 (not_or.mp h).2 h₀⟩
    exact (hy.scale _).change_value (mul_zero _)
  have hh := ((Mean.univ fun i => Mean.univ (ha i)).scale (1/order d))
  simp only [Finset.sum_const_zero,mul_zero] at hh
  have hg : Mean μ 0 (fun x => Velocity.backward M f x - part (star k) M f x) :=
    hh.congr fun x => (star_defect hd k M hf.smooth x).symm
  have hv : Mean μ (∫ x, Velocity.backward M f x ∂μ) (Velocity.backward M f) :=
    ⟨hi (hf.backward M),rfl⟩
  have hp : Mean μ (∫ x, Velocity.backward M f x ∂μ) (part (star k) M f) :=
    ((hv.sub hg).change_value (sub_zero _)).congr fun _ => sub_sub_cancel _ _
  exact ⟨hp.integrable,hp.value.symm⟩

theorem rot_cutoff_zero (h : ∀ f : Scalar d, ContDiff ℝ ∞ f → HasCompactSupport f →
    pairing μ (rot i j f) = 0) (hf : ContDiff ℝ ∞ f) (hi : Integrable (rot i j f) μ) :
    (∫ x, rot i j f x ∂μ) = 0 := by
  have ha (n : ℕ) : (∫ x, cut n x * rot i j f x ∂μ) = 0 := by
    have he : rot i j (clip n f) = fun x => cut n x * rot i j f x := by
      funext x
      change X (.inr (i,j)) (fun y => cut n y * f y) x = _
      rw [X_mul _ (smooth_cut n) hf]
      change rot i j (cut n) x * f x + _ = _
      rw [rot_cut,zero_mul,zero_add]
      rfl
    rw [← he]
    exact h _ (clip_smooth n hf) (clip_compact n _)
  have hl : Tendsto (fun n => ∫ x, cut n x * rot i j f x ∂μ) atTop
      (𝓝 (∫ x, rot i j f x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |rot i j f x|)
      (fun n => (smooth_cut n).continuous.aestronglyMeasurable.mul hi.aestronglyMeasurable)
      hi.abs ?_ ?_
    · intro n
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ cut n x from bump.nonneg)]
      exact mul_le_of_le_one_left (abs_nonneg _) bump.le_one
    refine ae_of_all _ fun x => ?_
    simpa only [one_mul] using (cut_limit x).mul_const (rot i j f x)
  exact tendsto_nhds_unique hl (tendsto_const_nhds.congr fun n => (ha n).symm)

#print axioms match_star
#print axioms rot_cutoff_zero

end Dual

end
end Landau.Sharp
