module
public import Sharp.Arc28Continuous
public import Sharp.Arc28Secant
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


theorem compact_close {E : Type*} [MetricSpace E] {S : Set E} (hs : IsCompact S)
    {F : ℝ × E → ℝ} (hc : ContinuousOn F (Icc 0 1 ×ˢ S)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h in 𝓝[≥] (0:ℝ), ∀ z ∈ S, |F (h,z)-F (0,z)| ≤ ε := by
  have hu := (isCompact_Icc.prod hs).uniformContinuousOn_of_continuous hc
  obtain ⟨δ,hδ,hb⟩ := Metric.uniformContinuousOn_iff.mp hu ε he
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min hδ zero_lt_one))] with h h0 h1 z hz
  have hh : 0 ≤ h := h0
  have hd : h < δ ∧ h < 1 := lt_min_iff.mp h1
  have hg : dist (h,z) ((0:ℝ),z) < δ := by
    rw [Prod.dist_eq,dist_self,Real.dist_eq,sub_zero,abs_of_nonneg hh]
    exact max_lt hd.1 hδ
  simpa only [Real.dist_eq] using
    (hb (h,z) ⟨⟨hh,hd.2.le⟩,hz⟩ (0,z) ⟨⟨le_rfl,zero_le_one⟩,hz⟩ hg).le

theorem increment_close (i : Key) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h in 𝓝[≥] (0:ℝ), ∀ q ∈ Icc (0:ℝ) 1, |increment q h i - slope q i| ≤ ε := by
  have hc : Continuous (fun u : ℝ × ℝ => increment u.2 u.1 i) :=
    (increment_continuous i).comp (continuous_snd.prodMk continuous_fst)
  simpa only [increment_zero] using compact_close isCompact_Icc hc.continuousOn he

def growth (w : State) := 1 + ∑ i, (w i)^4

theorem one_growth (w : State) : 1 ≤ growth w :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

theorem normalize (w : State) :
    ∃ t : ℝ, 1 ≤ t ∧ t^4 ≤ growth w ∧ (t⁻¹ • w) ∈ Metric.closedBall (0:State) 1 := by
  let t := max 1 ‖w‖
  have ht : 1 ≤ t := le_max_left _ _
  have hp : 0 < t := zero_lt_one.trans_le ht
  refine ⟨t,ht,?_,?_⟩
  · have hi : (Finset.univ : Finset Coord).Nonempty := ⟨.zr,Finset.mem_univ _⟩
    obtain ⟨i,_,hm⟩ := Finset.exists_max_image Finset.univ (fun i => |w i|) hi
    have hn : ‖w‖ ≤ |w i| := by
      rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
      exact fun j => by simpa only [Real.norm_eq_abs] using hm j (Finset.mem_univ _)
    have hh := Finset.single_le_sum (f:=fun j => w j^4) (fun j _ => by positivity)
      (Finset.mem_univ i)
    rcases le_total ‖w‖ 1 with h|h
    · simpa [t,max_eq_left h] using one_growth w
    rw [show t=‖w‖ from max_eq_right h]
    have hu := pow_le_pow_left₀ (norm_nonneg _) hn 4
    rw [show |w i|^4=(w i)^4 from Even.pow_abs (by decide : Even 4) _] at hu
    exact hu.trans (hh.trans (le_add_of_nonneg_left zero_le_one))
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
  exact le_max_right _ _

#print axioms normalize
#print axioms increment_close

end Arc

end
end Landau.Sharp
