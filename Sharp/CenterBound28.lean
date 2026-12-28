module
public import Sharp.CenterExcess28
public import Sharp.CenterBorder28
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

/-- Bound for the original smooth problem, at every positive time. -/
theorem bound (hd : 2 ≤ d) (hb : b ∈ Icc (0:ℝ) 1) (ht : 0 < t) :
    (d:ℝ)+incrementFloor d b t ≤ Thin.restricted d b t := by
  let _ : NeZero d := ⟨by omega⟩
  rcases hb.2.eq_or_lt with he|hl
  · simpa [he,incrementFloor] using Thin.lower_restricted hd ht (show (1:ℝ) ≤ 1 from le_rfl)
  exact (add_le_add_right (floor_le hd hb ht) _).trans
    ((excess_le hd hb ht).trans (border hd ⟨hb.1,hl⟩ ht))

theorem strict_lower (hd : 2 ≤ d) (hb : b ∈ Ico (0:ℝ) 1) (ht : 0 < t) :
    (d:ℝ) < Thin.restricted d b t := by
  apply lt_of_lt_of_le _ (bound hd ⟨hb.1,hb.2.le⟩ ht)
  have h := normRate_pos hd
  have hp := thermalFactor_pos d t
  have h0 := hb.1
  have hx := sub_pos.mpr hb.2
  exact lt_add_of_pos_right _ (by unfold incrementFloor; positivity)

def constant (d : ℕ) (k : ℝ) := normRate d / (3*normRate d + k)

theorem constant_pos (hd : 2 ≤ d) (hk : 0 ≤ a) : 0 < constant d a := by
  have h := normRate_pos hd
  unfold constant
  positivity

theorem asymptotic (hd : 2 ≤ d) {η : ℝ → ℝ} (ha : 0 ≤ a)
    (hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ η t)
    (hη : Tendsto (fun t => η t/t) (𝓝[>] (0:ℝ)) (𝓝 a))
    (hr : r < (d:ℝ)+constant d a) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), r < Thin.restricted d (η t) t := by
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have he : Tendsto η (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hh := hη.mul ht
    rw [mul_zero] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with t h
    exact div_mul_cancel₀ _ (show 0 < t from h).ne'
  have hR : Tendsto (thermalFactor d) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have hl := (ht.const_mul (-relaxationRate d)).rexp
    rw [mul_zero,Real.exp_zero] at hl
    exact hl
  have hn := normRate_pos hd
  have hu : Tendsto (fun t => (d:ℝ)+incrementFloor d (η t) t) (𝓝[>] (0:ℝ))
      (𝓝 ((d:ℝ)+constant d a)) := by
    have h := (((((tendsto_const_nhds (x := (1:ℝ))).sub he).pow 2).const_mul
      (normRate d)).mul (hR.pow 2)).div (hη.const_add (3*normRate d)) (by positivity)
    simp only [sub_zero,one_pow,mul_one] at h
    exact h.const_add (d:ℝ)
  filter_upwards [self_mem_nhdsWithin,hp,he.eventually (gt_mem_nhds zero_lt_one),
    hu.eventually (lt_mem_nhds hr)] with t h0 h1 h2 h3
  exact h3.trans_le (bound hd ⟨h1,h2.le⟩ h0)

#print axioms bound
#print axioms strict_lower
#print axioms asymptotic

end Center

end
end Landau.Sharp
