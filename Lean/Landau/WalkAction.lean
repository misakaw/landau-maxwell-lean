module

public import Landau.WalkSupport

@[expose] public section

/-! The candidate infinitesimal generator is smooth in space, compactly
supported on every compact test, and continuous uniformly in time. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000


variable {d : ℕ} {φ : Space d → ℝ}

section
variable {X : Type*} [TopologicalSpace X] {x b v : X → Space d} {z : X → ℝ}

theorem second_cont (hφ : ContDiff ℝ ∞ φ)
    (hx : Continuous x) (hb : Continuous b) (hv : Continuous v) (hz : Continuous z) :
    Continuous (fun u => secondArc φ (x u) (b u) (v u) (z u)) := by
  have ha : Continuous (fun u => arc (x u) (b u) (v u) (z u)) := by unfold arc; fun_prop
  have ht (i : Fin d) : Continuous (fun u => tangent (b u) (v u) (z u) i) := by
    simp only [tangent,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  unfold secondArc
  apply continuous_finsetSum
  intro i _
  apply Continuous.add
  · exact (continuous_const.mul ((continuous_apply i).comp hb)).mul
      ((smooth_D i hφ).continuous.comp ha)
  · exact (ht i).mul (continuous_finsetSum Finset.univ fun j _ =>
      (ht j).mul ((smooth_D j (smooth_D i hφ)).continuous.comp ha))

theorem action_cont (hφ : ContDiff ℝ ∞ φ)
    (hx : Continuous x) (hb : Continuous b) (hv : Continuous v) (hz : Continuous z) :
    Continuous (fun u => localAction φ (x u) (b u) (v u) (z u)) :=
  (((second_cont hφ hx hb hv hz).add (second_cont hφ hx hb hv.neg hz)).div_const _).div_const _

end

namespace System
variable (S : System d)

def op (t : ℝ) (φ : Space d → ℝ) (x : Space d) :=
  uniform (fun a => localAction φ x (S.drift x) (S.noise a t x) 0)

theorem op_zero (t : ℝ) {x : Space d} (hx : x ∉ tsupport φ) : S.op t φ x = 0 := by
  simp only [op,action_vanish hx,uniform,Finset.sum_const_zero,mul_zero]

theorem op_compact (t : ℝ) (hc : HasCompactSupport φ) : HasCompactSupport (S.op t φ) :=
  .intro hc.isCompact (fun _ => S.op_zero t)

theorem op_joint (hφ : ContDiff ℝ ∞ φ) :
    Continuous (fun u : Phase d => S.op u.1 φ u.2) := by
  apply Continuous.const_mul
  exact continuous_finsetSum _ (fun a _ => action_cont hφ continuous_snd
    (S.drift_smooth.continuous.comp continuous_snd) (S.joint a) continuous_const)

theorem op_smooth (t : ℝ) (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (S.op t φ) := by
  unfold op uniform
  simp only [action_zero,along]
  have hb := S.drift_smooth
  have hv := S.noise_smooth
  fun_prop

theorem op_bound (T : ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 T, ∀ x, ‖S.op t φ x‖ ≤ B := by
  obtain ⟨B,hb⟩ := (isCompact_Icc (a := 0) (b := T) |>.prod hc.isCompact).exists_bound_of_continuousOn
    (S.op_joint hφ).continuousOn
  refine ⟨|B|,abs_nonneg _,fun t ht x => ?_⟩
  by_cases hx : x ∈ tsupport φ
  · exact (hb (t,x) ⟨ht,hx⟩).trans (le_abs_self _)
  rw [S.op_zero t hx,norm_zero]
  exact abs_nonneg _

theorem op_modulus (T : ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ u ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |u-t| < δ → ∀ x,
      |S.op u φ x-S.op t φ x| ≤ ε := by
  obtain ⟨δ,hδ,hh⟩ := compact_modulus (isCompact_Icc (a := 0) (b := T))
    hc.isCompact (S.op_joint hφ) he
  refine ⟨δ,hδ,fun u hu t ht h x => ?_⟩
  by_cases hx : x ∈ tsupport φ
  · exact hh u hu t ht (by rwa [Real.dist_eq]) x hx
  rw [S.op_zero u hx,S.op_zero t hx,sub_self,abs_zero]
  exact he.le

end System
end
end Landau.Velocity.Walk
