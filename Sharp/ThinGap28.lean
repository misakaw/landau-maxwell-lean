module
public import Sharp.ThinElliptic28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Thin

open Landau.Dynamics Landau.Velocity.Atom


variable {k : ℝ}

def Gap (d : ℕ) (k : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ ξ : Curve d, MomentFlow ξ →
    (∀ j, k*t ≤ diffusivity (ξ 0) j) → ScaledD ξ t ≤ (d:ℝ)+1-ε

def Band (d : ℕ) (k K : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ ξ : Curve d, MomentFlow ξ →
    ∀ i, MinDiffusion (ξ 0) (diffusivity (ξ 0) i) →
      k*t ≤ diffusivity (ξ 0) i → diffusivity (ξ 0) i ≤ K*t →
        ScaledD ξ t ≤ (d:ℝ)+1-ε

/-- Only a bounded interval of positive ratios is relevant. -/
theorem gap_of_band (h : Band d k 64) : Gap d k := by
  obtain ⟨ε,hε,he⟩ := h
  refine ⟨min ε (1/2),lt_min hε (by norm_num),?_⟩
  filter_upwards [self_mem_nhdsWithin,he] with t ht hb ξ hξ hk
  obtain ⟨i,hi⟩ := Small.min_exists hξ
  rcases le_total (diffusivity (ξ 0) i) (64*t) with hl|hl
  · exact (hb _ hξ i hi (hk i) hl).trans (sub_le_sub_left (min_le_left _ _) _)
  have hh := outside hξ ht (fun j => hl.trans (hi.2.2 j))
  linarith only [hh,min_le_right ε (1/2:ℝ)]

theorem gap_of_large (hk : 64 ≤ k) : Gap d k := by
  refine gap_of_band ⟨1/2,by norm_num,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht ξ hξ i hi hb _
  have h₀ := (mul_le_mul_of_nonneg_right hk (show 0 < t from ht).le).trans hb
  exact (outside hξ ht (fun j => h₀.trans (hi.2.2 j))).trans_eq (by ring)

theorem restricted_gap (hd : 2 ≤ d) (h : Gap d k) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
      restricted d (k*t) t ≤ (d:ℝ)+1-ε := by
  obtain ⟨ε,hε,he⟩ := h
  let c := min ε (1/2)
  have hc : 0 ≤ (d:ℝ)+1-c := by
    unfold c
    linarith [min_le_right ε (1/2:ℝ),Nat.cast_nonneg (α := ℝ) d]
  refine ⟨c,lt_min hε (by norm_num),?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with t hh ht
  have hp := Peak.exp_pos (show 0 < t from ht)
  have hu : ENNReal.ofReal (Real.exp (2*t)-1) * supD d (k*t) t ≤
      ENNReal.ofReal ((d:ℝ)+1-c) := by
    simp only [supD,ENNReal.mul_iSup]
    exact iSup_le fun _ => iSup_le fun hf => iSup_le fun ha =>
      physical_transfer hd ht hf ha fun ξ hξ hk =>
        (hh _ hξ hk).trans (sub_le_sub_left (min_le_left _ _) _)
  rw [← ENNReal.ofReal_toReal (sup_finite hd ht (k*t)),← ENNReal.ofReal_mul hp.le] at hu
  exact (ENNReal.ofReal_le_ofReal_iff hc).mp hu

#print axioms gap_of_band
#print axioms restricted_gap

end Thin

end
end Landau.Sharp
