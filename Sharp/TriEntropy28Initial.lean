module
public import Sharp.TriEntropy28Profile
public import Sharp.ShiftMain28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriEntropy
open TriBayes TriGauss AngleMix

variable {n : ℕ} {w : Fin n → ℝ}

open Landau.Dynamics Landau.Velocity.Atom Landau.Velocity.Walk
open Landau.Angular Landau.Sharp.Dual Landau.Sharp.Dual.Prompt
open TriMoment TriMoment.Rotation
variable {ι : Type} [Fintype ι] {A : Cloud ι 3} {μ : Measure (Space 3)}
variable {s t l δ η : ℝ}

variable {p : ι → ℝ} {v : ι → Tag} {u ε : ℝ}

theorem launch_side (hu : 0 < u) (v : Tag) :
    r2 (Shift.off 0 (v.launch u)) = 2*u*v.L := by
  rw [Shift.off_sq,← length_r2,← transverse_eq,Tag.launch_perp,Real.sq_sqrt hu.le]

def labelSlope (μ : Measure (Space 3)) (u : ℝ) (v : Tag) :=
  deriv (Shift.dilation μ 0 (TriPulse.instant (Rotation.root u)) (v.launch u)) 1

theorem initial_label (hu : u ∈ Ioc (0:ℝ) (77/1521)) (hε : 0 < ε)
    (hr : Shift.Rays μ 0 (TriPulse.instant (Rotation.root u)) ε) (z : Tag) :
    labelSlope μ u z ≤ (4*ε)*z.L := by
  have ht := TriPulse.instant_pos (grid_root hu).band
  have hd := (hr.dilation_bound ht (z.launch u) (show (0:ℝ) ≤ 1 by norm_num)).2
  rw [launch_side hu.1,mul_one,← mul_div_assoc] at hd
  refine hd.trans ((div_le_iff₀ ht).mpr ?_)
  linarith only [mul_le_mul_of_nonneg_right (TriPulse.twice hu)
    (mul_nonneg hε.le z.L_nonneg)]

theorem Data.initial_limit (hc : TimeLaw) (h : Data p v t s l η) (hu : u ∈ Ioc (0:ℝ) s) :
    Tendsto (profile p v u l 0) atTop
      (𝓝 (∑ i, p i * labelSlope (rounded (u*l)) u (v i))) := by
  have hd := h.deficit (Ioc_subset_Icc_self hu)
  unfold profile
  exact tendsto_finsetSum _ fun i _ =>
    (action_limit hc (h.interval hu) (h.moving hu) (rounded_standard hd)
      (rounded_aligned hd) (v i)).const_mul _

/-- Take the width small first, and only then refine the finite mesh.
The estimate uses the short-time rays for the rounded prescription,
regardless of the weights of the running labels. -/
theorem Data.initial (hc : TimeLaw) (h : Data p v t s l η) (hε : 0 < ε) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ᶠ N in atTop, profile p v u l 0 N < ε := by
  have hr := TriPulse.root_tendsto.eventually
    (Shift.uniform_rays (by decide : 2 ≤ 3) (half_pos hε))
  filter_upwards [hr,Ioc_mem_nhdsGT h.window.pos] with u hru hu
  have hd := h.deficit (Ioc_subset_Icc_self hu)
  have hr' := hru 0 _ (rounded_standard hd) (rounded_min hd)
  refine (h.initial_limit hc hu).eventually (gt_mem_nhds ?_)
  calc
    _ ≤ ∑ i, p i * (4*(ε/2)*(v i).L) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (initial_label (h.interval hu) (half_pos hε) hr' (v i)) (h.wt i)
    _ = 4*(ε/2)*l := by
      rw [← h.mass,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ < ε := by linarith only [hε,mul_le_mul_of_nonneg_left h.fraction hε.le]

#print axioms initial_label
#print axioms Data.initial

end TriEntropy
end
end Landau.Sharp
