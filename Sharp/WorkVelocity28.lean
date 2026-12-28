module
public import Sharp.WorkHeat28
public import Sharp.LawTangent
public import Sharp.ClockRectIntegral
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

variable {R : Curve d} {β : ℝ → ℝ} {Y Z V : Ω → Space d} {W : ℝ → Ω → Space d}


theorem shift_limit (t : ℝ) :
    Tendsto (fun r => t+r) (𝓝[≠] (0:ℝ)) (𝓝 t) := by
  have hid : Tendsto (fun r : ℝ => r) (𝓝[≠] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  simpa only [add_zero] using (tendsto_const_nhds (x := t)).add hid

theorem Heat.velocity (h : Heat M R ν β) (ht : 0 < t)
    (hy : MeasurePreserving Y P (ν t)) (hV : ∀ i, MemLp (fun z => V z i) 2 P)
    (hz : ∀ᶠ r in 𝓝[≠] (0:ℝ), MeasurePreserving (travel Y (W r) r) P (ν (t+r)))
    (herr : ∀ i, Tendsto (fun r => ∫ z, (W r z i - V z i)^2 ∂P)
      (𝓝[≠] (0:ℝ)) (𝓝 0)) : Vel P V W := by
  refine ⟨hV,?_,herr⟩
  filter_upwards [hz,clock_event ht zero_lt_one] with r hr hi i
  have ha := h.preserving hi.2.1 hr i
  have hb := h.preserving ht hy i
  have hn := hi.1
  convert (ha.sub hb).const_mul r⁻¹ using 1
  funext z
  simp [travel,hn]

theorem Heat.observed (h : Heat M R ν β) (ht : 0 < t) (hy : MeasurePreserving Y P (ν t))
    (hz : ∀ᶠ r in 𝓝[≠] (0:ℝ), MeasurePreserving (travel Y (W r) r) P (ν (t+r)))
    (V : Ω → Space d) (i : Fin d) :
    Observed P V W (fun z => D i (field R β t) (Y z))
      (fun r z => D i (field R β (t+r)) (travel Y (W r) r z)) ((β t)⁻¹+1) := by
  have hb := h.pos t ht
  refine ⟨(h.sample_score ht hy i).1,?_,?_⟩
  · have hl := ((h.cont.tendsto t).comp (shift_limit t)).inv₀ hb.ne'
    filter_upwards [hz,clock_event ht zero_lt_one,hl.eventually (gt_mem_nhds
      (lt_add_one ((β t)⁻¹)))] with r hr hi hr'
    have hh := h.sample_score hi.2.1 hr i
    exact ⟨hh.1,hh.2.trans (le_of_lt hr')⟩
  · intro z r hr hv
    have ha := (shift_limit t).comp hr
    have he : Tendsto (fun n => travel Y (W (r n)) (r n) z) atTop (𝓝 (Y z)) := by
      apply tendsto_pi_nhds.mpr
      intro j
      have hl := (hr.mono_right nhdsWithin_le_nhds).mul (tendsto_pi_nhds.mp hv j)
      simpa only [zero_mul,add_zero,travel] using hl.const_add (Y z j)
    exact score_limit h.base ht hb ha ((h.cont.tendsto t).comp ha) he i

theorem Heat.work_limit [IsFiniteMeasure P] (h : Heat M R ν β) (ht : 0 < t)
    (hy : MeasurePreserving Y P (ν t))
    (hz : ∀ᶠ r in 𝓝[≠] (0:ℝ), MeasurePreserving (travel Y (W r) r) P (ν (t+r)))
    (hv : Vel P V W) :
    Tendsto (fun r => workPair P (field R β (t+r)) (travel Y (W r) r) (W r))
      (𝓝[≠] (0:ℝ)) (𝓝 (workPair P (field R β t) Y V)) :=
  tendsto_finsetSum _ fun i _ => (h.observed ht hy hz V i).limit hv i

theorem Heat.fixed_limit (h : Heat M R ν β) (ht : 0 < t)
    (hy : MeasurePreserving Y P (ν t)) (hv : Vel P V W) :
    Tendsto (fun r => workPair P (field R β t) Y (W r)) (𝓝[≠] (0:ℝ))
      (𝓝 (workPair P (field R β t) Y V)) :=
  tendsto_finsetSum _ fun i _ => scalar_pair_limit (h.sample_score ht hy i).1
    (hv.1 i) (hv.2.1.mono fun _ h => h i) (hv.2.2 i)

#print axioms Heat.work_limit

end Work

end
end Landau.Sharp
