module

public import Landau.AtomCells

@[expose] public section

/-! Every bounded ball lies in its rescaled cell for all sufficiently small times. -/

namespace Landau.Velocity.Atom
open MeasureTheory Set Filter Topology Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h t : ℝ}

variable {ι : Type*} [Fintype ι]


variable {w : Space d}

theorem width_sq_le (μ : Measure (Space d)) (hh : h ∈ Ioc (0:ℝ) 1) (i : Fin d) :
    width μ h i ^ 2 ≤ h := by
  unfold width
  split
  · nlinarith [hh.1,hh.2]
  · exact (Real.sq_sqrt hh.1.le).le

theorem dist_center (μ : Measure (Space d)) (z : Space d) (hh : h ∈ Ioc (0:ℝ) 1) (v : Space d) :
    dist v z ≤ Real.sqrt h * ‖toAtom μ z h v‖ := by
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hw := width_pos μ hh.1 i
  have hv := congrFun (from_to μ z hh.1 v) i
  change z i + width μ h i * toAtom μ z h v i = v i at hv
  rw [Pi.sub_apply,show v i-z i = width μ h i * toAtom μ z h v i by linarith,norm_mul,
    Real.norm_eq_abs (width _ _ _),abs_of_pos hw]
  exact mul_le_mul ((Real.le_sqrt hw.le hh.1.le).mpr (width_sq_le μ hh i))
    (norm_le_pi_norm _ _) (norm_nonneg _) (Real.sqrt_nonneg _)

theorem center_gap (μ : Measure (Space d)) (z w : Space d) (hh : h ∈ Ioc (0:ℝ) 1) (x : Space d) :
    dist z w ≤ Real.sqrt h * (‖x‖ + ‖toAtom μ w h (fromAtom μ z h x)‖) := by
  have hi := dist_center μ z hh (fromAtom μ z h x)
  rw [dist_comm,to_from μ z hh.1] at hi
  rw [mul_add]
  exact (dist_triangle _ _ _).trans (add_le_add hi (dist_center μ w hh _))

theorem separate (μ : Measure (Space d)) (hne : z ≠ w) (R : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x : Space d, ‖x‖ ≤ R →
      R < ‖toAtom μ w h (fromAtom μ z h x)‖ := by
  have hl : Tendsto (fun h => Real.sqrt h * (R+R)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [Real.sqrt_zero,zero_mul] using!
      ((Real.continuous_sqrt.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds).mul_const (R+R)
  filter_upwards [hl.eventually_lt_const (dist_pos.mpr hne),
    Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with h hb hh
  intro x hx
  by_contra! he
  exact hb.not_ge ((center_gap μ z w ⟨hh.1,hh.2.le⟩ x).trans
    (mul_le_mul_of_nonneg_left (add_le_add hx he) (Real.sqrt_nonneg _)))

theorem Cloud.exhaust (A : Cloud ι d) (i : ι) (R : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Metric.closedBall (0 : Space d) R ⊆ A.region h i := by
  have hu : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ j : ι, i ≠ j → ∀ x : Space d, ‖x‖ ≤ R →
      R < ‖toAtom A.start (A.z j) h (fromAtom A.start (A.z i) h x)‖ := by
    apply eventually_all.mpr
    intro j
    rcases eq_or_ne i j with rfl|hij
    · simp
    · exact (separate _ (A.distinct.ne hij) R).mono (fun _ h _ => h)
  filter_upwards [hu,self_mem_nhdsWithin] with h hh hp
  intro x hx j
  rw [Metric.mem_closedBall,dist_zero_right] at hx
  rcases eq_or_ne i j with rfl|hij
  · exact ⟨le_rfl,fun _ => le_rfl⟩
  have he : A.score h i (fromAtom A.start (A.z i) h x) < A.score h j (fromAtom A.start (A.z i) h x) := by
    rw [score,to_from _ _ (show 0 < h from hp)]
    exact hx.trans_lt (hh j hij x hx)
  exact ⟨he.le,fun h' => (he.ne h').elim⟩

end
end Landau.Velocity.Atom
