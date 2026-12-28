module
public import Sharp.EntropyCoupling
public import Sharp.WorkComparison28
public import Sharp.WorkIncrement28
public import Sharp.MovingDensity28
public import Sharp.TagRegular
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open Landau.Dynamics Landau.Velocity.Atom
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

namespace Shift

/-- The coupling inequality for an arbitrary curve of probability measures
with second moments; no heat-flow or `MomentFlow` hypothesis is used. -/
theorem logMix_entropy_drop (hd : 2 ≤ d) {R : ℝ → Measure (Space d)} (s a b : ℝ)
    (hs : 0 < s) (hprob : ∀ t, IsProbabilityMeasure (R t))
    (hmom : ∀ t, SecondMoments (R t)) (X : ℝ → Ω → Space d)
    (hXa : MeasurePreserving (X a) P (law (logMix (R a) 1 s)))
    (hXb : MeasurePreserving (X b) P (law (logMix (R b) 1 s)))
    [IsProbabilityMeasure P] :
    Moving.H (law (logMix (R a) 1 s)) - Moving.H (law (logMix (R b) 1 s)) ≤
      (∑ i : Fin d, (∫ (w : Ω), (X b w i - X a w i)^2 ∂P)) / (2*s) -
        ∑ i : Fin d, (∫ (w : Ω), D i (logMix (R a) 1 s) (X a w) * (X b w i - X a w i) ∂P) := by
  let ua := logMix (R a) 1 s
  let ub := logMix (R b) 1 s
  let : IsProbabilityMeasure (R a) := hprob a
  let : IsProbabilityMeasure (R b) := hprob b
  let : IsProbabilityMeasure (law ua) := by
    dsimp [ua]
    exact prob_logMix (μ := R a) (r := 1) hs
  let : IsProbabilityMeasure (law ub) := by
    dsimp [ub]
    exact prob_logMix (μ := R b) (r := 1) hs
  have hprepa : Prepared ua := (hmom a).prepared_mix_general 1 hs
  have hprepb : Prepared ub := (hmom b).prepared_mix_general 1 hs
  have hma : Mean (law ua) (Moving.H (law ua)) ua := by
    refine ⟨Moving.integrable_log hd hprepa, ?_⟩
    simpa [Moving.H, entropyAt] using
      (Moving.entropy_eq (ν := fun _ => law ua) (t := a) hprepa (by rfl)).symm
  have hmb : Mean (law ub) (Moving.H (law ub)) ub := by
    refine ⟨Moving.integrable_log hd hprepb, ?_⟩
    simpa [Moving.H, entropyAt] using
      (Moving.entropy_eq (ν := fun _ => law ub) (t := b) hprepb (by rfl)).symm
  have hdiff (i : Fin d) : MemLp (fun w : Ω => X b w i - X a w i) 2 P :=
    (hprepb.velocity i).comp_measurePreserving hXb |>.sub
      ((hprepa.velocity i).comp_measurePreserving hXa)
  have hsq (i : Fin d) : Mean P (∫ (w : Ω), (X b w i - X a w i)^2 ∂P)
      (fun w : Ω => (X b w i - X a w i)^2) := ⟨(hdiff i).integrable_sq,rfl⟩
  have hscore (i : Fin d) : Mean P
      (∫ (w : Ω), D i ua (X a w) * (X b w i - X a w i) ∂P)
      (fun w : Ω => D i ua (X a w) * (X b w i - X a w i)) :=
    ⟨(hprepa.score i).comp_measurePreserving hXa |>.integrable_mul (hdiff i),rfl⟩
  have hl := (hma.preserving hXa).sub (hmb.preserving hXb)
  have hr := (((Mean.univ hsq).div (2*s)).sub (Mean.univ hscore)).add
    (((Work.ratio (R a) (R b) hs hs).preserving hXb).sub
      (Mean.const 1))
  rw [sub_self, add_zero] at hr
  apply hl.le_of_le hr
  intro (w : Ω)
  have hc := logMix_support (R a) 1 hs (X a w) (X b w)
  have hq : logMix (R a) 1 s (X b w) - logMix (R b) 1 s (X b w) ≤
      mix (R a) 1 s (X b w) / mix (R b) 1 s (X b w) - 1 :=
    log_ratio_le (mix_pos _ 1 (R a) hs) (mix_pos _ 1 (R b) hs)
  simp only [r2, Pi.sub_apply] at hc
  dsimp [ua, ub]
  linarith only [hc,hq]

/-- Along a path with constant sample velocity, the preceding coupling
inequality has the usual quadratic-speed and work form. -/
theorem logMix_path_drop (hd : 2 ≤ d) {R : ℝ → Measure (Space d)}
    (s a b : ℝ) (hs : 0 < s) (hprob : ∀ t, IsProbabilityMeasure (R t))
    (hmom : ∀ t, SecondMoments (R t)) (X : ℝ → Ω → Space d)
    (W : Ω → Space d)
    (hpath : ∀ a b w, X b w - X a w = (b-a) • W w)
    (hXa : MeasurePreserving (X a) P (law (logMix (R a) 1 s)))
    (hXb : MeasurePreserving (X b) P (law (logMix (R b) 1 s)))
    [IsProbabilityMeasure P] :
    Moving.H (law (logMix (R a) 1 s)) - Moving.H (law (logMix (R b) 1 s)) ≤
      (b-a)^2 * speedSq P W / (2*s) - (b-a) *
        workPair P (logMix (R a) 1 s) (X a) W := by
  have h := logMix_entropy_drop hd s a b hs hprob hmom X hXa hXb
  have hcoord (w : Ω) (i : Fin d) :
      X b w i - X a w i = (b-a) * W w i := by
    simpa using congrFun (hpath a b w) i
  have hscore (w : Ω) (i : Fin d) :
      D i (logMix (R a) 1 s) (X a w) * ((b-a) * W w i) =
        (b-a) * (D i (logMix (R a) 1 s) (X a w) * W w i) := by ring
  simp_rw [hcoord, mul_pow, integral_const_mul, hscore, integral_const_mul] at h
  unfold speedSq workPair
  convert h using 1
  simp [Finset.mul_sum, mul_comm]

/-- If all smoothed laws are realized by one constant-velocity coupling,
the entropy curve is differentiable and its derivative is the score work.
The law curve R is arbitrary apart from probability and second moments. -/
theorem logMix_entropy_derivative (hd : 2 ≤ d) [IsProbabilityMeasure P]
    {R : ℝ → Measure (Space d)} (s : ℝ) (hs : 0 < s)
    (hprob : ∀ t, IsProbabilityMeasure (R t))
    (hmom : ∀ t, SecondMoments (R t)) (X : ℝ → Ω → Space d)
    (W : Ω → Space d)
    (hpath : ∀ a b w, X b w - X a w = (b-a) • W w)
    (hpres : ∀ t, MeasurePreserving (X t) P (law (logMix (R t) 1 s)))
    (G : ℝ → ℝ) (hG : Continuous G)
    (hwork : ∀ t, workPair P (logMix (R t) 1 s) (X t) W = G t)
    (t : ℝ) :
    HasDerivAt (fun z => Moving.H (law (logMix (R z) 1 s))) (G t) t := by
  let F : ℝ → ℝ := fun z => Moving.H (law (logMix (R z) 1 s))
  let c : ℝ := speedSq P W / (2*s)
  have hbracket (z : ℝ) (hz : z ≠ t) :
      min (G t - (z-t)*c) (G z + (z-t)*c) ≤ slope F t z ∧
        slope F t z ≤ max (G t - (z-t)*c) (G z + (z-t)*c) := by
    let h := z-t
    have hne : h ≠ 0 := sub_ne_zero.mpr hz
    have hforward := logMix_path_drop hd s t z hs hprob hmom X W hpath
      (hpres t) (hpres z)
    have hbackward := logMix_path_drop hd s z t hs hprob hmom X W hpath
      (hpres z) (hpres t)
    rw [hwork t] at hforward
    rw [hwork z] at hbackward
    have hf : F t - F z ≤ h^2*c - h*G t := by
      dsimp [F, c, h]
      convert hforward using 1
      ring
    have hb : F z - F t ≤ h^2*c + h*G z := by
      dsimp [F, c, h]
      convert hbackward using 1
      ring
    have hlo : h * (G t - h*c) ≤ F z - F t := by
      nlinarith [hf]
    have hhi : F z - F t ≤ h * (G z + h*c) := by
      nlinarith [hb]
    have hb := Work.signed_bracket hne hlo hhi
    simpa only [F, h, slope, vsub_eq_sub, smul_eq_mul, div_eq_mul_inv] using hb
  have hid : Tendsto (fun z : ℝ => z-t) (𝓝[≠] t) (𝓝 0) := by
    convert (tendsto_id.mono_left nhdsWithin_le_nhds).sub_const t using 1 <;> simp
  have hG' : Tendsto G (𝓝[≠] t) (𝓝 (G t)) :=
    hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hL : Tendsto (fun z => G t - (z-t)*c) (𝓝[≠] t) (𝓝 (G t)) := by
    simpa using tendsto_const_nhds.sub (hid.mul_const c)
  have hU : Tendsto (fun z => G z + (z-t)*c) (𝓝[≠] t) (𝓝 (G t)) := by
    simpa using hG'.add (hid.mul_const c)
  change HasDerivAt F (G t) t
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [min_self] using hL.min hU)
    (by simpa only [max_self] using hL.max hU)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hbracket z hz).1
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hbracket z hz).2

end Shift
end
end Landau.Sharp
