module

public import Landau.WalkTest

@[expose] public section

/-! Continuous dependence of the terminal law at time one, starting from the origin. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000



variable {d : ℕ} {C h : ℝ} {S : ℝ → System d} {U : System d}

theorem dirac_second (z : Space d) : SecondMoments (Measure.dirac z) :=
  moments_of_weight (integrable_dirac eNorm_lt_top)

theorem mesh_one (n : ℕ) : mesh 1 n ≤ 1 := by simpa [mesh] using scale_le n

theorem mesh_exact (n : ℕ) : ((n+1:ℕ):ℝ)*mesh 1 n = 1 := by
  simp only [mesh,scale,Nat.cast_add,Nat.cast_one,one_mul]
  field_simp

variable [NeZero d]

def terminal (U : System d) := U.curve (Measure.dirac 0) 1 1

instance terminal_prob (U : System d) : IsProbabilityMeasure (terminal U) := U.curve_prob _ _

theorem System.Growth.terminal_moment (h : U.Growth C 1) :
    Integrable weight (terminal U) ∧ (∫ x, weight x ∂terminal U) ≤ Real.exp (1+3*C) := by
  have hv := h.curve_moment (dirac_second 0) zero_lt_one (show (1:ℝ) ∈ Icc 0 1 from
    ⟨zero_le_one,le_rfl⟩)
  refine ⟨hv.1,hv.2.trans_eq ?_⟩
  rw [integral_dirac]
  simp [weight,r2]

theorem Parametric.moments (hs : Parametric S) :
    ∃ B : ℝ, ∀ h ∈ Icc (0:ℝ) 1, Integrable weight (terminal (S h)) ∧
      (∫ x, weight x ∂terminal (S h)) ≤ B := by
  obtain ⟨C,hp,hc⟩ := hs.local_control
  exact ⟨_,fun _ h => (hs.growth hp hc h).terminal_moment⟩

theorem Parametric.converges (hs : Parametric S) {φ : Space d → ℝ}
    (hφ : Continuous φ) (hk : HasCompactSupport φ) :
    Tendsto (fun h => pairing (terminal (S h)) φ) (𝓝[>] (0:ℝ))
      (𝓝 (pairing (terminal (S 0)) φ)) := by
  obtain ⟨C,hp,hc⟩ := hs.local_control
  obtain ⟨B,hb⟩ := hk.exists_bound_of_continuous hφ
  refine Metric.tendsto_nhds.mpr (fun ε he => ?_)
  obtain ⟨K,hK,hmod⟩ := compact_test_modulus hφ hk (by positivity : 0 < ε/3)
  let E := Real.exp (4+3*(8*C))
  have he' : 0 < E := Real.exp_pos _
  let η := ε / (3*K*E)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [hs.near hc hη,Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with u hu hh
  have hg := hs.growth hp hc (show u ∈ Icc (0:ℝ) 1 from ⟨hh.1.le,hh.2.le⟩)
  have hg' := hs.growth hp hc (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
  have ht := ((hg.end_limit (dirac_second 0) zero_lt_one hφ hb).sub
    (hg'.end_limit (dirac_second 0) zero_lt_one hφ hb)).abs
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (le_of_tendsto ht (Eventually.of_forall (fun n =>
    hu.test hg hη.le (mesh_pos zero_lt_one n).le (mesh_one n) (mesh_exact n).le
      hφ hk hK.le hmod))) ?_
  change ε/3 + K*(E*η) < ε
  have hz : K*(E*η) = ε/3 := by unfold η; field_simp
  linarith

end
end Landau.Velocity.Walk
