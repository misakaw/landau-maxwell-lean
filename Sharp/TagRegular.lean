module
public import Landau.EndpointLimit

@[expose] public section
namespace Landau.Velocity
open MeasureTheory Set
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000

variable {d : ℕ} {μ : Measure (Space d)} {p : Space d → ℝ} {r s : ℝ}

def momentEnvelopeMass (μ : Measure (Space d)) (r : ℝ) (p : Space d → ℝ) : ℝ :=
  (1 + r^2 * (∫ y, r2 y ∂μ)) * (∫ z, p z) +
    ∑ i, (2*r*firstMoment μ i * (∫ z, z i * p z) +
      ∫ z, z i * (z i * p z))

theorem SecondMoments.mean_average_weighted [IsProbabilityMeasure μ]
    (h : SecondMoments μ) (hp : GaussTerm p) (r : ℝ) :
    Mean volume (momentEnvelopeMass μ r p)
      (fun x => momentWeight x * average μ r p x) := by
  let m0 : ℝ := ∫ z, p z
  have hm0 : Mean volume m0 p := ⟨hp.integrable, rfl⟩
  have hm1 (i : Fin d) : Mean volume (∫ z, z i * p z) (fun z => z i * p z) :=
    ⟨(hp.coord i).integrable, rfl⟩
  have hm2 (i : Fin d) : Mean volume (∫ z, z i * (z i * p z))
      (fun z => z i * (z i * p z)) := ⟨((hp.coord i).coord i).integrable, rfl⟩
  have hbase := (Mean.const (μ := μ) 1).shift hm0 r
  have hrad := ((h.total).shift hm0 r).scale (r^2)
  have hparts (i : Fin d) := ((h.mean_coord i).shift (hm1 i) r).scale (2*r)
    |>.add ((Mean.const (μ := μ) 1).shift (hm2 i) r)
  have hsum := Mean.univ hparts
  have hall := (hbase.add hrad).add hsum
  have hprod : Mean (μ.prod volume) (momentEnvelopeMass μ r p)
      (fun q => momentWeight q.2 * p (q.2-r • q.1)) := by
    refine (hall.change_value ?_).congr fun q => ?_
    · dsimp [momentEnvelopeMass, m0]
      rw [h.total.value]
      simp only [one_mul]
      ring_nf
    · simp only [momentWeight, r2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        one_mul, add_mul, Finset.sum_mul, Finset.mul_sum, add_assoc]
      congr 1
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring_nf
  refine hprod.marginal.congr fun x => ?_
  change (∫ y, momentWeight x * p (x-r • y) ∂μ) = _
  rw [integral_const_mul]
  rfl

def ProbEnvelope (ν : Curve d) (r s : ℝ) (w : Space d → ℝ) (F : Path d) : Prop :=
  ∃ p : Space d → ℝ, GaussTerm p ∧ ∀ t, 0 ≤ t → IsProbabilityMeasure (ν t) → ∀ x,
    ‖mix (ν t) r s x * F t x‖ ≤ w x * average (ν t) r p x

abbrev ProbSquared (ν : Curve d) (r s : ℝ) (w : Space d → ℝ) (F : Path d) :=
  ProbEnvelope ν r s w (fun t x => F t x ^ 2)

namespace ProbEnvelope
variable {ν : Curve d} {r s : ℝ} {w : Space d → ℝ} {F G : Path d}

theorem congr (h : ProbEnvelope ν r s w F)
    (he : ∀ t, 0 ≤ t → IsProbabilityMeasure (ν t) → ∀ x, F t x = G t x) :
    ProbEnvelope ν r s w G := by
  obtain ⟨p,hp,hb⟩ := h
  refine ⟨p,hp,fun t ht hn x => ?_⟩
  rw [← he t ht hn x]
  exact hb t ht hn x

theorem mono (h : ProbEnvelope ν r s w F)
    (he : ∀ t, 0 ≤ t → IsProbabilityMeasure (ν t) → ∀ x, ‖G t x‖ ≤ ‖F t x‖) :
    ProbEnvelope ν r s w G := by
  obtain ⟨p,hp,hb⟩ := h
  refine ⟨p,hp,fun t ht hn x => ?_⟩
  have hbound := hb t ht hn x
  calc
    ‖mix (ν t) r s x * G t x‖ = ‖mix (ν t) r s x‖ * ‖G t x‖ := norm_mul _ _
    _ ≤ ‖mix (ν t) r s x‖ * ‖F t x‖ :=
      mul_le_mul_of_nonneg_left (he t ht hn x) (norm_nonneg _)
    _ = ‖mix (ν t) r s x * F t x‖ := (norm_mul _ _).symm
    _ ≤ w x * average (ν t) r p x := hbound

theorem add (h : ProbEnvelope ν r s w F) (k : ProbEnvelope ν r s w G) :
    ProbEnvelope ν r s w (fun t x => F t x + G t x) := by
  obtain ⟨p,hp,h₁⟩ := h
  obtain ⟨q,hq,h₂⟩ := k
  refine ⟨p+q,hp.plus hq,fun t ht hn x => ?_⟩
  let _ := hn
  have havg : average (ν t) r (fun y => p y+q y) x =
      average (ν t) r p x + average (ν t) r q x := by
    unfold average
    rw [integral_add (hp.affine_integrable (ν t) x r) (hq.affine_integrable (ν t) x r)]
  change ‖mix (ν t) r s x * (F t x + G t x)‖ ≤
    w x * average (ν t) r (fun y => p y+q y) x
  rw [mul_add, havg]
  calc
    ‖mix (ν t) r s x * F t x + mix (ν t) r s x * G t x‖ ≤
        ‖mix (ν t) r s x * F t x‖ + ‖mix (ν t) r s x * G t x‖ := norm_add_le _ _
    _ ≤ w x * average (ν t) r p x + w x * average (ν t) r q x :=
      add_le_add (h₁ t ht hn x) (h₂ t ht hn x)
    _ = w x * (average (ν t) r p x + average (ν t) r q x) := by ring

theorem scale (c : ℝ) (h : ProbEnvelope ν r s w F) :
    ProbEnvelope ν r s w (fun t x => c * F t x) := by
  obtain ⟨p,hp,hb⟩ := h
  refine ⟨(fun x => (abs c)*p x),hp.scale (abs c),fun t ht hn x => ?_⟩
  have havg : average (ν t) r (fun y => (abs c)*p y) x =
      abs c * average (ν t) r p x := by
    unfold average
    rw [integral_const_mul]
  calc
    ‖mix (ν t) r s x * (c * F t x)‖ = abs c * ‖mix (ν t) r s x * F t x‖ := by
      simp only [norm_mul, Real.norm_eq_abs]
      ring
    _ ≤ abs c * (w x * average (ν t) r p x) :=
      mul_le_mul_of_nonneg_left (hb t ht hn x) (abs_nonneg c)
    _ = w x * (abs c * average (ν t) r p x) := by ring
    _ = w x * average (ν t) r (fun y => (abs c)*p y) x := by rw [havg]

theorem sub (h : ProbEnvelope ν r s w F) (k : ProbEnvelope ν r s w G) :
    ProbEnvelope ν r s w (fun t x => F t x-G t x) :=
  (h.add (k.scale (-1))).congr fun _ _ _ _ => by ring

theorem product (h : ProbSquared ν r s w F) (k : ProbSquared ν r s w G) :
    ProbEnvelope ν r s w (fun t x => F t x * G t x) := by
  refine (h.add k).mono ?_
  intro t ht hn x
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (sq_nonneg (F t x)) (sq_nonneg (G t x)))]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (F t x + G t x)],
    by nlinarith [sq_nonneg (F t x - G t x)]⟩

theorem sub_square (h : ProbSquared ν r s w F) (k : ProbSquared ν r s w G) :
    ProbSquared ν r s w (fun t x => F t x-G t x) := by
  refine ((h.add k).scale 2).mono ?_
  intro t ht hn x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
  exact le_trans (by nlinarith [sq_nonneg (F t x + G t x)]) (le_abs_self _)

theorem add_square (h : ProbSquared ν r s w F) (k : ProbSquared ν r s w G) :
    ProbSquared ν r s w (fun t x => F t x+G t x) :=
  ((h.add k).scale 2).mono fun t _ _ x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (F t x-G t x)]

theorem square_scale (c : ℝ) (h : ProbSquared ν r s w F) :
    ProbSquared ν r s w (fun t x => c*F t x) :=
  (h.scale (c^2)).congr fun _ _ _ _ => (mul_pow _ _ _).symm

theorem enlarge (h : ProbEnvelope ν r s (fun _ => 1) F) :
    ProbEnvelope ν r s momentWeight F := by
  obtain ⟨p,hp,hb⟩ := h
  refine ⟨p,hp,fun t ht hn x => ?_⟩
  have hx := hb t ht hn x
  rw [one_mul] at hx
  exact hx.trans (le_mul_of_one_le_left ((norm_nonneg _).trans hx)
    (le_add_of_nonneg_right (r2_nonneg x)))

theorem coord_square (h : ProbSquared ν r s (fun _ => 1) F) (i : Fin d) :
    ProbSquared ν r s momentWeight (fun t x => x i * F t x) := by
  obtain ⟨p,hp,hb⟩ := h
  refine ⟨p,hp,fun t ht hn x => ?_⟩
  have hx := hb t ht hn x
  rw [one_mul] at hx
  have hi : (x i)^2 ≤ momentWeight x :=
    (Finset.single_le_sum (f := fun j => (x j)^2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  dsimp only
  rw [mul_pow, mul_left_comm, norm_mul, Real.norm_eq_abs ((x i)^2),
    abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul hi hx (norm_nonneg _) ((sq_nonneg _).trans hi)

theorem score (ν : Curve d) (r s : ℝ) (i : Fin d) (hs : 0 < s) :
    ProbSquared ν r s (fun _ => 1) (fun t => D i (flowLog ν r s t)) := by
  refine ⟨_,(score_polynomial i s).noisy hs 2,fun t _ ht x => ?_⟩
  let _ := ht
  dsimp only [flowLog]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mix_pos x r (ν t) hs).le
    (sq_nonneg _)), one_mul]
  exact (score_conditional i (ν t) r hs).square x (score_polynomial i s) hs

theorem score_fourth (ν : Curve d) (r s : ℝ) (i : Fin d) (hs : 0 < s) :
    ProbEnvelope ν r s (fun _ => 1)
      (fun t x => D i (flowLog ν r s t) x ^ 4) := by
  refine ⟨_,(score_polynomial i s).noisy hs 4,fun t _ ht x => ?_⟩
  let _ := ht
  dsimp only [flowLog]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mix_pos x r (ν t) hs).le
    (by positivity)), one_mul]
  exact (score_conditional i (ν t) r hs).fourth x (score_polynomial i s) hs

theorem score_product (ν : Curve d) (r s : ℝ) (i j : Fin d) (hs : 0 < s) :
    ProbSquared ν r s (fun _ => 1)
      (fun t x => D i (flowLog ν r s t) x * D j (flowLog ν r s t) x) := by
  refine ((score_fourth ν r s i hs).add (score_fourth ν r s j hs)).mono ?_
  intro t _ _ x
  let p := D i (flowLog ν r s t) x
  let q := D j (flowLog ν r s t) x
  change ‖(p*q)^2‖ ≤ ‖p^4+q^4‖
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  linarith [sq_nonneg (p^2-q^2),sq_nonneg (p*q)]

theorem relative (ν : Curve d) (r s : ℝ) (i j : Fin d) (hs : 0 < s) :
    ProbSquared ν r s (fun _ => 1)
      (fun t => relativeHess (flowLog ν r s t) i j) := by
  refine ⟨_,(second_polynomial i j s).noisy hs 2,fun t _ ht x => ?_⟩
  let _ := ht
  dsimp only [flowLog]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mix_pos x r (ν t) hs).le
    (sq_nonneg _)), one_mul]
  exact (hess_conditional i j (ν t) r hs).square x (second_polynomial i j s) hs

theorem hessian (ν : Curve d) (r s : ℝ) (i j : Fin d) (hs : 0 < s) :
    ProbSquared ν r s (fun _ => 1)
      (fun t => D i (D j (flowLog ν r s t)) ) :=
  (sub_square (relative ν r s i j hs) (score_product ν r s i j hs)).congr
    fun _ _ _ _ => by unfold relativeHess; ring

theorem rotation (ν : Curve d) (r s : ℝ) (i j : Fin d) (hs : 0 < s) :
    ProbSquared ν r s momentWeight (fun t => rot i j (flowLog ν r s t)) :=
  sub_square (coord_square (score ν r s j hs) i) (coord_square (score ν r s i hs) j)

theorem mixed (ν : Curve d) (r s : ℝ) (i j k : Fin d) (hs : 0 < s) :
    ProbSquared ν r s momentWeight
      (fun t => D k (rot i j (flowLog ν r s t))) := by
  have h₁ := sub_square (coord_square (hessian ν r s j k hs) i)
    (coord_square (hessian ν r s i k hs) j)
  have h₂ := square_scale (if k = i then 1 else 0 : ℝ) (score ν r s j hs).enlarge
  have h₃ := square_scale (if k = j then 1 else 0 : ℝ) (score ν r s i hs).enlarge
  refine (sub_square (add_square h₁ h₂) h₃).congr fun t _ _ x => ?_
  dsimp only [flowLog]
  rw [D_rot i j k x (smooth_logMix (ν t) r hs)]
  rfl

end ProbEnvelope

theorem ProbEnvelope.square_mem_moments {ν : Curve d} {t r s : ℝ} {F : Path d}
    (h : ProbSquared ν r s momentWeight F) (ht : 0 ≤ t)
    [IsProbabilityMeasure (ν t)] (hm : SecondMoments (ν t)) (hs : 0 < s)
    (hc : Continuous (F t)) :
    MemLp (F t) 2 (law (logMix (ν t) r s)) := by
  let _ := (inferInstance : IsProbabilityMeasure (ν t))
  obtain ⟨p,hp,hb⟩ := h
  rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable,
    law_integrable (smooth_logMix (ν t) r hs)]
  simp_rw [exp_logMix (ν t) r hs]
  exact (hm.mean_average_weighted hp r).integrable.mono'
    ((smooth_mix r (ν t) hs).continuous.mul (hc.pow 2)).aestronglyMeasurable
    (ae_of_all _ fun x => by
      have hx := hb t ht (inferInstance : IsProbabilityMeasure (ν t)) x
      simpa only [Function.comp_apply] using hx)

theorem SecondMoments.prepared_mix_general [IsProbabilityMeasure μ]
    (h : SecondMoments μ) (r : ℝ) (hs : 0 < s) :
    Prepared (logMix μ r s) := by
  let ν : Curve d := fun _ => μ
  have hu := smooth_logMix μ r hs
  refine ⟨hu,(h.mixed_moments r hs).velocity,?_,?_,?_,?_⟩
  · intro i
    exact (ProbEnvelope.score ν r s i hs).enlarge.square_mem_moments
      (t := 0) le_rfl h hs (smooth_D i hu).continuous
  · intro i j
    exact (ProbEnvelope.hessian ν r s i j hs).enlarge.square_mem_moments
      (t := 0) le_rfl h hs (smooth_D i (smooth_D j hu)).continuous
  · intro i j
    exact (ProbEnvelope.rotation ν r s i j hs).square_mem_moments
      (t := 0) le_rfl h hs (smooth_rot i j hu).continuous
  · intro i j k
    exact (ProbEnvelope.mixed ν r s i j k hs).square_mem_moments
      (t := 0) le_rfl h hs (smooth_D k (smooth_rot i j hu)).continuous

theorem SecondMoments.info_le_inv [IsProbabilityMeasure μ]
    (h : SecondMoments μ) (b : ℝ) (hb : 0 < b) (i : Fin d) :
    info (logMix μ 1 b) i ≤ b⁻¹ := by
  let u := logMix μ 1 b
  have hu : ContDiff ℝ ∞ u := smooth_logMix μ 1 hb
  have hscore : MemLp (D i u) 2 (law u) := (h.prepared_mix_general 1 hb).score i
  have hsquare : Integrable (fun x => (D i u x)^2) (law u) :=
    (memLp_two_iff_integrable_sq hscore.aestronglyMeasurable).mp hscore
  have hleft : Mean volume (info u i)
      (fun x => mix μ 1 b x * (D i u x)^2) := by
    have hi : Integrable (fun x => mix μ 1 b x * (D i u x)^2) := by
      have h := (law_integrable hu).mp hsquare
      simpa only [u, exp_logMix μ 1 hb] using h
    refine ⟨hi,?_⟩
    calc
      ∫ x, mix μ 1 b x * (D i u x)^2 = ∫ x, Real.exp (u x) * (D i u x)^2 := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by simp [u, exp_logMix μ 1 hb]
      _ = ∫ x, (D i u x)^2 ∂law u := (law_integral hu _).symm
      _ = info u i := (energy_eq u (D i u)).symm
  have hnoise : Mean volume b⁻¹ (noisyPower (normalScore b i) b 2) := by
    have hscaled := (mean_gauss_pair i i hb).scale (b⁻¹ ^ 2)
    refine (hscaled.change_value ?_).congr fun z => ?_
    · rw [ite_eq_left rfl]
      field_simp [ne_of_gt hb]
    · dsimp [noisyPower, normalScore]
      ring
  have havg0 := ((Mean.const (μ := μ) 1).shift hnoise 1).marginal
  have havg : Mean volume b⁻¹
      (fun x => average μ 1 (noisyPower (normalScore b i) b 2) x) := by
    refine (havg0.change_value (by ring)).congr fun x => ?_
    simp [average, one_smul]
  have hcond : ∀ x, mix μ 1 b x * (D i u x)^2 ≤
      average μ 1 (noisyPower (normalScore b i) b 2) x := by
    intro x
    simpa only [u] using
      (score_conditional i μ 1 hb).square x (score_polynomial i b) hb
  exact hleft.le_of_le havg hcond

end
end Landau.Velocity

#print axioms Landau.Velocity.SecondMoments.prepared_mix_general
#print axioms Landau.Velocity.SecondMoments.info_le_inv
