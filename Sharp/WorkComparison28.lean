module
public import Sharp.WorkHeat28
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


theorem ratio (μ η : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (ha : 0 < a) (hb : 0 < b) :
    Mean (law (logMix η 1 b)) 1 (fun y => mix μ 1 a y / mix η 1 b y) := by
  have hm := mean_mix μ 1 ha
  have hu := smooth_logMix η 1 hb
  have he (y : Space d) :
      Real.exp (logMix η 1 b y) * (mix μ 1 a y / mix η 1 b y) = mix μ 1 a y := by
    rw [exp_logMix η 1 hb y]
    field_simp [(mix_pos y 1 η hb).ne']
  constructor
  · rw [law_integrable hu]
    exact hm.integrable.congr (Eventually.of_forall fun y => (he y).symm)
  · rw [law_integral hu]
    exact (integral_congr_ae (Eventually.of_forall he)).trans hm.value

variable [IsProbabilityMeasure P]

/-- A transport bound for the true unsmoothed entropy. The two
endpoints may have different positive Gaussian convolution widths. -/
theorem Heat.compare (h : Heat M R ν β) (ha : 0 < a) (hb : 0 < b)
    (hy : MeasurePreserving Y P (ν a)) (hz : MeasurePreserving Z P (ν b)) :
    entropyAt ν a - entropyAt ν b ≤
      (∑ i, ∫ z, (Z z i-Y z i)^2 ∂P)/(2*β a) -
        ∑ i, ∫ z, D i (field R β a) (Y z) * (Z z i-Y z i) ∂P := by
  let _ := h.base.prob _ ha.le
  let _ := h.base.prob _ hb.le
  have hd (i : Fin d) : MemLp (fun z => Z z i - Y z i) 2 P :=
    (h.preserving hb hz i).sub (h.preserving ha hy i)
  have hk (i : Fin d) : Mean P (∫ z, (Z z i - Y z i)^2 ∂P)
      (fun z => (Z z i - Y z i)^2) := ⟨(hd i).integrable_sq,rfl⟩
  have he (i : Fin d) : Mean P (∫ z, D i (field R β a) (Y z) * (Z z i - Y z i) ∂P)
      (fun z => D i (field R β a) (Y z) * (Z z i - Y z i)) :=
    ⟨(h.sample_score ha hy i).1.integrable_mul (hd i),rfl⟩
  have hl := ((h.mean_log ha).preserving hy).sub ((h.mean_log hb).preserving hz)
  rw [h.out _ hb] at hz
  have hr := (((Mean.univ hk).div (2*β a)).sub (Mean.univ he)).add
    (((ratio (R a) (R b) (h.pos a ha) (h.pos b hb)).preserving hz).sub (Mean.const 1))
  rw [sub_self,add_zero] at hr
  apply hl.le_of_le hr
  intro z
  have hc := logMix_support (R a) 1 (h.pos a ha) (Y z) (Z z)
  have hr' : logMix (R a) 1 (β a) (Z z) - logMix (R b) 1 (β b) (Z z) ≤
      mix (R a) 1 (β a) (Z z) / mix (R b) 1 (β b) (Z z) - 1 :=
    log_ratio_le (mix_pos (Z z) 1 (R a) (h.pos a ha))
      (mix_pos (Z z) 1 (R b) (h.pos b hb))
  simp only [r2,Pi.sub_apply] at hc
  unfold field
  linarith only [hc,hr']

#print axioms Heat.compare

end Work

end
end Landau.Sharp
