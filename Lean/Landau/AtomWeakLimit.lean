module

public import Landau.AtomSeparation

@[expose] public section

/-! Local weak limits of the uncut rescaled full mixture.
Any other atom makes a vanishing contribution in a fixed bounded window. -/

namespace Landau.Velocity.Atom
open MeasureTheory Set Filter Topology Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h t : ℝ}

variable {ι : Type*} [Fintype ι]


variable [NeZero d] {w : Space d} {φ : Space d → ℝ}

theorem distant (μ : Measure (Space d)) (hne : z ≠ w)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun h => pairing (component μ h z) (φ ∘ toAtom μ w h))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨B,hb⟩ := hc.exists_bound_of_continuous hφ
  obtain ⟨L,hl⟩ := hc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨C,hm⟩ := local_moments μ z
  refine Metric.tendsto_nhds.mpr (fun ε he => ?_)
  let a := ε / (|C|+1)
  have ha : 0 < a := by unfold a; positivity
  let R := max L (B/a)
  filter_upwards [separate μ hne R,Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with h hh ht
  obtain ⟨hi,hw⟩ := hm h ⟨ht.1.le,ht.2.le⟩
  rw [dist_zero_right,pairing,component,
    (from_embedding μ z ht.1).integral_map]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hi.const_mul a) ?_) ?_
  · refine ae_of_all _ fun x => ?_
    dsimp only [Function.comp_apply]
    by_cases hx : ‖x‖ ≤ R
    · have hz : toAtom μ w h (fromAtom μ z h x) ∉ tsupport φ := by
        intro hv
        have hy := hl hv
        rw [Metric.mem_closedBall,dist_zero_right] at hy
        exact (hh x hx).not_ge (hy.trans (le_max_left _ _))
      rw [image_eq_zero_of_notMem_tsupport hz,norm_zero]
      exact (mul_pos ha (weight_pos _)).le
    exact (hb _).trans ((div_le_iff₀' ha).mp
      ((le_max_right _ _).trans ((le_of_not_ge hx).trans (norm_weight _))))
  · rw [integral_const_mul]
    have h₁ : C < |C|+1 := by linarith [le_abs_self C]
    have h₂ : a * (|C|+1) = ε := div_mul_cancel₀ ε (by positivity)
    exact (mul_le_mul_of_nonneg_left hw ha.le).trans_lt
      ((mul_lt_mul_of_pos_left h₁ ha).trans_eq h₂)

theorem central (μ : Measure (Space d)) (z : Space d)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun h => pairing (component μ h z) (φ ∘ toAtom μ z h))
      (𝓝[>] (0:ℝ)) (𝓝 (pairing (localLaw μ z 0) φ)) := by
  apply (local_converges μ z hφ hc).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  simp only [pairing,component,(from_embedding μ z (show 0 < h from hh)).integral_map,
    Function.comp_apply,to_from _ _ (show 0 < h from hh)]

namespace Cloud
variable (A : Cloud ι d)

def combined (A : Cloud ι d) (h : ℝ) :=
  A.combine (fun i => component A.start h (A.z i))

instance combined_prob (h : ℝ) : IsProbabilityMeasure (A.combined h) := A.probability _

theorem weak_profile (i : ι) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun h => pairing (A.combined h) (φ ∘ toAtom A.start (A.z i) h))
      (𝓝[>] (0:ℝ)) (𝓝 (A.p i * pairing (localLaw A.start (A.z i) 0) φ)) := by
  classical
  have ht (j : ι) : Tendsto
      (fun h => A.p j * pairing (component A.start h (A.z j)) (φ ∘ toAtom A.start (A.z i) h))
      (𝓝[>] (0:ℝ))
      (𝓝 (if j = i then A.p i * pairing (localLaw A.start (A.z i) 0) φ else 0)) := by
    rcases eq_or_ne j i with rfl|hji
    · simp only [ite_true]
      exact (central _ _ hφ hc).const_mul _
    · simpa only [hji,ite_false,mul_zero] using!
        (distant A.start (A.distinct.ne hji) hφ hc).const_mul (A.p j)
  have hs := tendsto_finsetSum Finset.univ fun j _ => ht j
  rw [Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ i)] at hs
  apply hs.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hk : HasCompactSupport (φ ∘ toAtom A.start (A.z i) h) :=
    hc.comp_homeomorph (homeo A.start (A.z i) (show 0 < h from hh)).symm
  exact (A.integral_combination (m := fun j => component A.start h (A.z j)) (fun j =>
    (hφ.comp (toAtom_cont _ _ _)).integrable_of_hasCompactSupport hk)).symm

end Cloud

end
end Landau.Velocity.Atom
