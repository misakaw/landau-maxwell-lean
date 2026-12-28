module
public import Sharp.WorkCut28
public import Sharp.SpeedLimit
public import Sharp.TangentConvergence28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Work

variable {M : ℝ → Fin d → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}


variable {V : Ω → Space d} {W : ℝ → Ω → Space d}

def Vel (P : Measure Ω) (V : Ω → Space d) (W : ℝ → Ω → Space d) : Prop :=
  (∀ i, MemLp (fun w => V w i) 2 P) ∧
    (∀ᶠ h in 𝓝[≠] (0:ℝ), ∀ i, MemLp (fun w => W h w i) 2 P) ∧
      ∀ i, Tendsto (fun h => ∫ w, (W h w i - V w i)^2 ∂P)
        (𝓝[≠] (0:ℝ)) (𝓝 0)

theorem Vel.speed (hv : Vel P V W) (i : Fin d) :
    Tendsto (fun h => ∫ w, (W h w i)^2 ∂P)
      (𝓝[≠] (0:ℝ)) (𝓝 (∫ w, (V w i)^2 ∂P)) :=
  scalar_speed_limit (hv.1 i) (hv.2.1.mono fun _ h => h i) (hv.2.2 i)

theorem Vel.total (hv : Vel P V W) :
    Tendsto (fun h => speedSq P (W h)) (𝓝[≠] (0:ℝ)) (𝓝 (speedSq P V)) :=
  tendsto_finsetSum _ (fun i _ => hv.speed i)

theorem Vel.error (hv : Vel P V W) :
    Tendsto (fun h => ∫ w, r2 (W h w - V w) ∂P) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
  have he := tendsto_finsetSum Finset.univ (fun i _ => hv.2.2 i)
  rw [Finset.sum_const_zero] at he
  apply he.congr'
  filter_upwards [hv.2.1] with h hh
  simp only [r2,Pi.sub_apply]
  exact (integral_finsetSum Finset.univ (fun i _ => ((hh i).sub (hv.1 i)).integrable_sq)).symm

theorem Vel.in_measure [IsFiniteMeasure P] (hv : Vel P V W) :
    TendstoInMeasure P W (𝓝[≠] (0:ℝ)) V := by
  refine tendstoInMeasure_iff_measureReal_norm.mpr fun ε hε => ?_
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun _ =>
    lt_of_lt_of_le ha measureReal_nonneg,fun b hb => ?_⟩
  filter_upwards [hv.2.1,hv.error.eventually (gt_mem_nhds (show 0 < ε^2*b by positivity))]
    with h hh he
  have hi : Integrable (fun w => r2 (W h w - V w)) P := by
    simp only [r2,Pi.sub_apply]
    exact integrable_finsetSum _ fun i _ => ((hh i).sub (hv.1 i)).integrable_sq
  have hs : {w | ε ≤ ‖W h w - V w‖} ⊆ {w | ε^2 ≤ r2 (W h w - V w)} :=
    fun w hw => (pow_le_pow_left₀ hε.le hw 2).trans (Walk.norm_sq _)
  refine lt_of_le_of_lt (measureReal_mono hs) ?_
  rw [← mul_lt_mul_iff_right₀ (sq_pos_of_pos hε)]
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => r2_nonneg _)
    hi (ε^2)).trans_lt he

#print axioms Vel.in_measure

end Work

end
end Landau.Sharp
