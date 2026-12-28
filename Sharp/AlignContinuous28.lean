module
public import Sharp.AlignCompare28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Align

open Landau.Dynamics Landau.Velocity.Atom

variable {P : Space d ≃L[ℝ] Space d} {j : Fin d} {x y w : Space d} {c z u v : ℝ}

theorem price_cont (d : ℕ) : Continuous (price d) := by unfold price; fun_prop

theorem price_zero (d : ℕ) : price d 0 = 0 := by simp [price]

theorem price_growth (d : ℕ) (hr : 0 ≤ r) : price d r ≤ (d+1:ℝ)*r+d := by
  have hs : Real.sqrt r ≤ r+1 := by
    nlinarith [sq_nonneg (Real.sqrt r - 1),Real.sq_sqrt hr]
  unfold price
  nlinarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg d : (0:ℝ)≤d),hr]

variable [NeZero d]

theorem Comparison.basic (hc : Comparison d) (E : Experiment d)
    (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t) (x y : Space d) :
    kernelEntropy μ t y - kernelEntropy μ t x ≤
      price d (r2 (x-y) / bandClock d 0 t) := by
  let P := ContinuousLinearEquiv.refl ℝ (Space d)
  have hp : Orthogonal P := fun _ _ => rfl
  have hδ : MinDiffusion μ 0 := ⟨le_rfl,zero_le_one,hs.diffusivity_nonneg hd⟩
  have h₀ : ∀ i, r2 (P (e i)-e i) ≤ 0 := by intro i; simp [P,r2]
  have hb := flow_bound E hp hd hs ht.le le_rfl h₀ x y
  rw [mul_zero,add_zero] at hb
  refine (hc (E := E) hs hδ ht (point_law E μ ht.le x)
    (coupled_law E hp hd hs ht.le y) (MeasurableEquiv.refl _) hp.unit_volume
      (fun _ _ => rfl)).trans (price_mono d ?_)
  apply div_le_div_of_nonneg_right _ (bandClock_pos_of_pos hd le_rfl zero_le_one ht).le
  have he (p : Records d) : r2 (coupled E P μ t y p - point E μ t x p) =
      r2 (P (point E μ t x p) - coupled E P μ t y p) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [P,ContinuousLinearEquiv.refl_apply,Pi.sub_apply]
    ring
  exact (integral_congr_ae (ae_of_all _ he)).trans_le hb

theorem Comparison.osc (hc : Comparison d) (E : Experiment d)
    (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t) (x y : Space d) :
    |kernelEntropy μ t y - kernelEntropy μ t x| ≤
      price d (r2 (x-y) / bandClock d 0 t) := by
  have hb := hc.basic E hd hs ht y x
  have he : r2 (y-x) = r2 (x-y) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply]
    ring
  rw [he] at hb
  exact abs_le.mpr ⟨by linarith only [hb], hc.basic E hd hs ht x y⟩

theorem Comparison.cont (hc : Comparison d) (E : Experiment d)
    (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t) :
    Continuous (kernelEntropy μ t) := by
  rw [continuous_iff_continuousAt]
  intro x
  have he : Continuous (fun y => price d (r2 (x-y) / bandClock d 0 t)) :=
    (price_cont d).comp ((smooth_r2.continuous.comp (continuous_const.sub continuous_id)).div_const _)
  have hl : Tendsto (fun y => price d (r2 (x-y) / bandClock d 0 t)) (𝓝 x) (𝓝 0) := by
    have hl := he.tendsto x
    simpa only [sub_self, show r2 (0:Space d) = 0 by simp [r2], zero_div,price_zero] using hl
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun y => by rw [Real.dist_eq]; exact hc.osc E hd hs ht x y) hl

#print axioms Comparison.cont

end Align

end
end Landau.Sharp
