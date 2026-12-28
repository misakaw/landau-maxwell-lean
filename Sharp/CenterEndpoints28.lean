module
public import Sharp.CenterBound28
public import Sharp.CenterLower28
public import Sharp.ThinConcentration28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Center

open Landau.Dynamics Landau.Velocity.Atom

variable {η : ℝ → ℝ}

/-- The entire interval of thresholds k t ≤ b ≤ K t stays away from
both endpoints. The positive lower margin is effective. -/
theorem between (hd : 2 ≤ d) {k K : ℝ} (hk : 0 < k) (hK : k ≤ K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ b ∈ Icc (k*t) (K*t),
      (d:ℝ)+constant d K/2 ≤ Thin.restricted d b t ∧
      Thin.restricted d b t ≤ (d:ℝ)+1-ε := by
  have hp := hk.le.trans hK
  have hratio : Tendsto (fun t => K*t/t) (𝓝[>] (0:ℝ)) (𝓝 K) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (mul_div_cancel_right₀ _ (show 0 < t from ht).ne').symm
  have hlow := asymptotic hd (η := fun t => K*t) (r := (d:ℝ)+constant d K/2) hp
    (by filter_upwards [self_mem_nhdsWithin] with t ht using mul_nonneg hp (show 0 < t from ht).le) hratio (by linarith only [constant_pos hd hp])
  obtain ⟨ε,hε,he⟩ := Thin.smooth_gap hd hk
  refine ⟨ε,hε,?_⟩
  filter_upwards [hlow,he,self_mem_nhdsWithin] with t hl hu ht b hb
  exact ⟨hl.le.trans (antitone hd ht hb.2),(antitone hd ht hb.1).trans hu⟩

/-- The upper endpoint occurs exactly for sublinear thresholds. -/
theorem sharp_iff (hd : 2 ≤ d) (hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ η t) :
    Tendsto (fun t => Thin.restricted d (η t) t) (𝓝[>] (0:ℝ)) (𝓝 ((d:ℝ)+1)) ↔
      Tendsto (fun t => η t/t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  refine ⟨fun h => tendsto_order.2 ⟨?_,?_⟩,sharp hd hp⟩
  · intro k hk
    filter_upwards [self_mem_nhdsWithin,hp] with t ht he using
      hk.trans_le (div_nonneg he (show 0 < t from ht).le)
  intro k hk
  obtain ⟨ε,hε,hu⟩ := Thin.smooth_gap hd hk
  have hlt : (d:ℝ)+1-ε < (d:ℝ)+1 := sub_lt_self _ hε
  filter_upwards [self_mem_nhdsWithin,hu,h.eventually (lt_mem_nhds hlt)] with t ht hu' h'
  apply (div_lt_iff₀ (show 0 < t from ht)).mpr
  exact lt_of_not_ge fun he => h'.not_ge ((antitone hd ht he).trans hu')

/-- The lower endpoint occurs exactly for thresholds growing relative
to time. No regularity or monotonicity of the threshold is assumed. -/
theorem elliptic_iff (hd : 2 ≤ d) (he : ∀ᶠ t in 𝓝[>] (0:ℝ), η t ≤ 1) :
    Tendsto (fun t => Thin.restricted d (η t) t) (𝓝[>] (0:ℝ)) (𝓝 (d:ℝ)) ↔
      Tendsto (fun t => η t/t) (𝓝[>] (0:ℝ)) atTop := by
  refine ⟨fun h => tendsto_atTop.2 fun k => ?_,Thin.elliptic_limit hd he⟩
  let K := max k 1
  have hk : 0 < K := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨_,_,hu⟩ := between hd hk le_rfl
  have hlt : (d:ℝ) < (d:ℝ)+constant d K/2 :=
    lt_add_of_pos_right _ (half_pos (constant_pos hd hk.le))
  filter_upwards [self_mem_nhdsWithin,hu,h.eventually (gt_mem_nhds hlt)] with t ht hu' h'
  apply le_trans (le_max_left k 1)
  apply (le_div_iff₀ (show 0 < t from ht)).mpr
  apply le_of_not_gt
  intro hbad
  exact h'.not_ge ((hu' _ ⟨le_rfl,le_rfl⟩).1.trans (antitone hd ht hbad.le))

#print axioms between
#print axioms sharp_iff
#print axioms elliptic_iff

end Center

end
end Landau.Sharp
