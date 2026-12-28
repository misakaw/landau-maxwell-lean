module
public import Sharp.CenterSecant28
public import Sharp.CenterContrast28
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


variable {β τ : ℕ → ℝ} {θ C : ℝ} {η : ℝ → ℝ}

/-- The special central kernel alone approaches the unrestricted
short-time optimum even though all its visible initial energy vanishes. -/
theorem central_lower [NeZero d] (hd : 2 ≤ d) (hb : ∀ n, β n ∈ Icc (0:ℝ) 1)
    (ht : Tendsto τ atTop (𝓝[>] 0))
    (hc : Tendsto (fun n => β n/τ n) atTop (𝓝 0))
    (hC : C < (d:ℝ)+1) :
    ∀ᶠ n in atTop, C < Peak.value (point d (β n)) (τ n) := by
  obtain ⟨θ,hθ,hθC⟩ := forward hC
  have he := increment hd hb ht hc (zero_lt_one.trans hθ)
  rw [zero_increment] at he
  have hp : 0 < (((d:ℝ)+1)*Real.log θ-(θ-1)*C)/2 := half_pos (sub_pos.mpr hθC)
  filter_upwards [ht.eventually self_mem_nhdsWithin,he.eventually (gt_mem_nhds hp)]
    with n hn h
  have hu := secant hd (valid (d := d) (hb n)) (show 0 < τ n from hn) hθ
  apply (mul_lt_mul_iff_right₀ (sub_pos.mpr hθ)).mp
  refine lt_of_lt_of_le ?_ hu
  change H d (β n) (θ*τ n) - H d (β n) (τ n) - Moving.price d θ < _ at h
  unfold H Moving.price at h
  linarith only [h]

theorem above (hd : 2 ≤ d) (hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ η t)
    (hη : Tendsto (fun t => η t / t) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hC : C < (d:ℝ)+1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), C < Thin.restricted d (η t) t := by
  let _ : NeZero d := ⟨by omega⟩
  let a := fun t => η t + t^2
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlim : Tendsto (fun t => a t / t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hx := hη.add hid
    rw [add_zero] at hx
    apply hx.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hn := (show 0 < t from ht).ne'
    dsimp [a]
    field_simp
  have hsmall : ∀ᶠ t in 𝓝[>] (0:ℝ), η t ∈ Icc (0:ℝ) 1 ∧
      η t < a t ∧ a t ∈ Icc (0:ℝ) 1 := by
    filter_upwards [hp,self_mem_nhdsWithin,hlim.eventually (gt_mem_nhds zero_lt_one),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with t ht hn ha hu
    have hp' : 0 < t := hn
    have h₁ : η t < a t := lt_add_of_pos_right _ (by positivity)
    have h₂ := ((div_lt_one hp').mp ha).le.trans hu.le
    exact ⟨⟨ht,h₁.le.trans h₂⟩,h₁,ht.trans h₁.le,h₂⟩
  by_contra h
  obtain ⟨τ,hτ,hbad⟩ := exists_seq_forall_of_frequently
    ((not_eventually.mp h).and_eventually (hsmall.and self_mem_nhdsWithin))
  have hs := central_lower hd (β := a ∘ τ) (fun n => (hbad n).2.1.2.2) hτ
    (hlim.comp hτ) hC
  obtain ⟨n,hn⟩ := hs.exists
  obtain ⟨hh,⟨hb,ha,hb'⟩,ht⟩ := hbad n
  exact hh (hn.trans_le (relaxed_le hd (valid hb') hb
    (fun i => ha.trans_le (lower hd hb' i)) ht))

theorem at_most (hd : 2 ≤ d) (ht : 0 < t) (b : ℝ) :
    Thin.restricted d b t ≤ scaledSupremum d t := by
  apply mul_le_mul_of_nonneg_left _ (Peak.exp_pos ht).le
  apply ENNReal.toReal_mono (fixed_time_bounds (static_estimate hd) hd ht).1
  rw [← Paper.TwoBeamAudit.same_production hd ht]
  exact iSup_le fun f => iSup_le fun hf => iSup_le fun _ =>
    le_iSup_of_le f (le_iSup_of_le hf le_rfl)

theorem sharp (hd : 2 ≤ d) (hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ η t)
    (hη : Tendsto (fun t => η t / t) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun t => Thin.restricted d (η t) t) (𝓝[>] (0:ℝ)) (𝓝 ((d:ℝ)+1)) := by
  refine tendsto_order.2 ⟨fun _ hl => above hd hp hη hl,?_⟩
  intro c hc
  filter_upwards [self_mem_nhdsWithin,(sharp_short_time hd).eventually (gt_mem_nhds hc)]
    with t ht hu using (at_most hd ht _).trans_lt hu

#print axioms central_lower
#print axioms sharp

end Center

end
end Landau.Sharp
