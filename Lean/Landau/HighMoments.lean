module

public import Landau.Normalized
public import Landau.Conservation
public import Landau.SmoothedPDE

@[expose] public section

namespace Landau.Velocity.HighMoments

open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {d : ℕ} {m : Measure (Space d)}

lemma D2_r2 (i j : Fin d) (x : Space d) :
    D i (D j (r2 (d := d))) x = 2 * (if i = j then 1 else 0 : ℝ) := by
  have hfun : D j (r2 (d := d)) = fun y : Space d => 2 * y j := by
    funext y
    exact D_r2 j y
  rw [hfun, D_mul i x contDiff_const
    (contDiff_apply ℝ (fun _ : Fin d => ℝ) j),
    D_const, zero_mul, D_coord]
  ring1

lemma r2_polynomialMoment : Conservation.PolynomialMoment (r2 (d := d)) := by
  refine ⟨smooth_r2, ?_, ?_, ?_⟩
  · intro x
    rw [abs_of_nonneg (r2_nonneg x)]
    linarith [r2_nonneg x]
  · intro i x
    rw [D_r2]
    have h := Conservation.coordinate_abs_le_sqrt_r2 x i
    have hr : 0 ≤ Real.sqrt (r2 x) := Real.sqrt_nonneg _
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    nlinarith
  · intro i j x
    rw [D2_r2]
    by_cases hij : i = j <;> simp [hij]

lemma sum_tensor_diag (hd : 2 ≤ d) (x : Space d) :
    (∑ i, tensor x i i) = r2 x := by
  have ho : order d ≠ 0 := ne_of_gt (order_pos hd)
  have hsum : (∑ i, (r2 x - (x i) * (x i))) = ((d : ℝ) - 1) * r2 x := by
    simp [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, r2, sq]
    ring1
  calc
    (∑ i, tensor x i i) =
        (∑ i, ((r2 x) - x i * x i)) / order d := by
          simp [tensor]
          rw [← Finset.sum_div]
          congr 1
          rw [Finset.sum_sub_distrib]
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, r2]
    _ = r2 x := by
      rw [hsum, order]
      have ho' : (d : ℝ) - 1 ≠ 0 := ne_of_gt (order_pos hd)
      field_simp [ho']

lemma sum_tensor_diagonal_pick (x : Space d) (i : Fin d) :
    (∑ j, tensor x i j * (2 * (if i = j then 1 else 0 : ℝ))) =
      2 * tensor x i i := by
  classical
  rw [Finset.sum_eq_single i]
  · simp
    ring1
  · intro j hj hji
    have hnot : i ≠ j := Ne.symm hji
    simp [hnot]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

lemma kernel_r2_formula (hd : 2 ≤ d) (v w : Space d) :
    collisionKernel (r2 (d := d)) v w =
      2 * r2 (v - w) -
        2 * ∑ i, ((v i - w i) * v i + v i * (v i - w i)) := by
  have hfirst :
      (∑ i, ∑ j, tensor (v-w) i j *
        D i (D j (r2 (d := d))) v) = 2 * (∑ i, tensor (v-w) i i) := by
    simp_rw [D2_r2]
    simp_rw [sum_tensor_diagonal_pick]
    rw [← Finset.mul_sum]
  rw [collisionKernel, hfirst, sum_tensor_diag hd (v-w)]
  simp_rw [D_r2]
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  ring1

theorem collision_r2_zero [IsProbabilityMeasure m]
    (hm : SecondMoments m)
    (hc : ∀ i, firstMoment m i = 0) (hd : 2 ≤ d) :
    collision m (r2 (d := d)) = 0 := by
  let E : ℝ := ∑ i, diagonal m i
  have hdist := Landau.Velocity.mean_pair_dist hm hc
  have hdist' : Mean (m.prod m) (2 * E) (fun z : Space d × Space d => r2 (z.1-z.2)) := by
    simpa [E] using hdist
  have hDrift : Mean (m.prod m) (2 * E)
      (fun z : Space d × Space d =>
        ∑ i, ((z.1 i-z.2 i)*z.1 i + z.1 i*(z.1 i-z.2 i))) := by
    have hsum := Mean.univ fun i => Landau.Velocity.mean_pair_drift hm hc i i
    convert hsum using 1; simp [E, diagonal, Finset.mul_sum]
  have hmean : Mean (m.prod m) 0
      (fun z : Space d × Space d => collisionKernel (r2 (d := d)) z.1 z.2) := by
    have hh := (hdist'.scale 2).sub (hDrift.scale 2)
    have hcongr := hh.congr (fun z => (kernel_r2_formula hd z.1 z.2).symm)
    simpa using hcongr
  change (∫ z : Space d × Space d, collisionKernel (r2 (d := d)) z.1 z.2 ∂m.prod m) = 0
  simpa using hmean.value

variable {μ : Curve d}

theorem probability_at (h : Weak μ) (h0 : Normalized (μ 0))
    {t : ℝ} (ht : 0 ≤ t) : IsProbabilityMeasure (μ t) := by
  let _ : IsFiniteMeasure (μ t) := h.finite t ht
  let _ : IsFiniteMeasure (μ 0) := h.finite 0 le_rfl
  have hu : μ t univ = μ 0 univ :=
    (measureReal_eq_measureReal_iff (μ := μ t) (ν := μ 0)
      (s := univ) (t := univ)).mp (Conservation.mass_eq h ht)
  exact ⟨by rw [hu, h0.prob.measure_univ]⟩

theorem centered_at (h : Weak μ) (h0 : Normalized (μ 0))
    {t : ℝ} (ht : 0 ≤ t) (i : Fin d) : firstMoment (μ t) i = 0 := by
  rw [Conservation.firstMoment_eq h ht i, h0.centered i]

theorem energy_eq (h : Weak μ) (h0 : Normalized (μ 0))
    {t : ℝ} (ht : 0 ≤ t) : (∑ i, diagonal (μ t) i) = (d : ℝ) := by
  have hbal := Conservation.polynomial_balance r2_polynomialMoment h ht
  have hz : (∫ s in Icc 0 t, collision (μ s) (r2 (d := d))) = 0 := by
    calc
      (∫ s in Icc 0 t, collision (μ s) (r2 (d := d))) = ∫ s in Icc 0 t, (0 : ℝ) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        let _ : IsProbabilityMeasure (μ s) := probability_at h h0 hs.1
        exact collision_r2_zero (h.second s hs.1)
          (fun i => centered_at h h0 hs.1 i) h.dim
      _ = 0 := by simp
  rw [hz] at hbal
  have htValue : pairing (μ t) (r2 (d := d)) = ∑ i, diagonal (μ t) i :=
    (h.second t ht).total.value
  have hzeroValue : pairing (μ 0) (r2 (d := d)) = ∑ i, diagonal (μ 0) i :=
    h0.toSecondMoments.total.value
  rw [htValue, hzeroValue, h0.trace] at hbal
  linarith

theorem pairMoment_balance (h : Weak μ) (h0 : Normalized (μ 0))
    {t : ℝ} (ht : 0 ≤ t) (i j : Fin d) :
    rawMoment (μ t) i j - rawMoment (μ 0) i j =
      ∫ s in Icc 0 t,
        (4 / order d) * ((if i = j then ∑ k, diagonal (μ s) k else 0) -
          (d : ℝ) * rawMoment (μ s) i j) := by
  have hbal := Conservation.polynomial_balance (Conservation.pairMoment_spec i j) h ht
  have hformula (s : ℝ) (hs : 0 ≤ s) :
      collision (μ s) (Conservation.pairMoment i j) =
        (4 / order d) * ((if i = j then ∑ k, diagonal (μ s) k else 0) -
          (d : ℝ) * rawMoment (μ s) i j) := by
    let _ : IsProbabilityMeasure (μ s) := probability_at h h0 hs
    exact collision_pair (h.second s hs) (fun k => centered_at h h0 hs k) h.dim i j
  have hreplace : (∫ s in Icc 0 t, collision (μ s) (Conservation.pairMoment i j)) =
      ∫ s in Icc 0 t,
        (4 / order d) * ((if i = j then ∑ k, diagonal (μ s) k else 0) -
          (d : ℝ) * rawMoment (μ s) i j) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact hformula s hs.1
  rw [hreplace] at hbal
  simpa [Conservation.pairMoment, pairing, rawMoment] using hbal

theorem collision_moment_bound {p : Space d → ℝ}
    (hp : Conservation.PolynomialMoment p) (h : Weak μ) {b : ℝ} (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 b, |collision (μ t) p| ≤ C := by
  obtain ⟨C, hC, hbound⟩ := Conservation.collision_cutMoment_time_bound hp h hb
  obtain ⟨C₁, C₂, hC₁, hC₂, hb₁, hb₂⟩ := Conservation.bump_first_second_bounds
  refine ⟨C, hC, ?_⟩
  intro t ht
  have hm := h.finite t ht.1
  have hm2 := h.second t ht.1
  have hlim := Conservation.collision_cutMoment_tendsto hp h.dim (μ t) hm hm2
    C₁ C₂ hC₁ hC₂ hb₁ hb₂
  have habs := hlim.abs
  have hseq : ∀ n,
      |collision (μ t) (Conservation.cutMoment p n)| ≤ C := hbound t ht
  exact le_of_tendsto habs (Eventually.of_forall hseq)

theorem collision_moment_integrable {p : Space d → ℝ}
    (hp : Conservation.PolynomialMoment p) (h : Weak μ) {b : ℝ} (hb : 0 ≤ b) :
    IntegrableOn (fun t => collision (μ t) p) (Icc 0 b) := by
  obtain ⟨C, hC, hbound⟩ := collision_moment_bound hp h hb
  have hCint : IntegrableOn (fun _ : ℝ => C) (Icc 0 b) volume := integrableOn_const
  have hFn : ∀ n, AEStronglyMeasurable
      (fun t => collision (μ t) (Conservation.cutMoment p n))
      (volume.restrict (Icc 0 b)) := by
    intro n
    let F : ℝ → ℝ := fun t => pairing (μ t) (Conservation.cutMoment p n)
    have hFc : ContinuousOn F (Ici (0 : ℝ)) := by
      apply h.cont
      · exact (Conservation.smooth_cutMoment hp n).continuous
      · exact Conservation.compact_cutMoment p n
    exact (h.equation (Conservation.cutMoment p n)
      (Conservation.smooth_cutMoment hp n) (Conservation.compact_cutMoment p n)).measurable hFc
  obtain ⟨C₁, C₂, hC₁, hC₂, hb₁, hb₂⟩ := Conservation.bump_first_second_bounds
  have hlim : ∀ᵐ t ∂volume.restrict (Icc 0 b),
      Tendsto (fun n => collision (μ t) (Conservation.cutMoment p n)) atTop
        (𝓝 (collision (μ t) p)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact Conservation.collision_cutMoment_tendsto hp h.dim (μ t)
      (h.finite t ht.1) (h.second t ht.1) C₁ C₂ hC₁ hC₂ hb₁ hb₂
  have hG : AEStronglyMeasurable (fun t => collision (μ t) p)
      (volume.restrict (Icc 0 b)) := aestronglyMeasurable_of_tendsto_ae atTop hFn hlim
  exact hCint.mono' hG <| by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa [Real.norm_eq_abs] using hbound t ht

theorem pairMoment_interval_balance (h : Weak μ) (h0 : Normalized (μ 0))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (i j : Fin d) :
    rawMoment (μ b) i j - rawMoment (μ a) i j =
      ∫ s in a..b,
        (4 / order d) * ((if i = j then (d : ℝ) else 0) -
          (d : ℝ) * rawMoment (μ s) i j) := by
  have hpb := pairMoment_balance h h0 (le_trans ha hab) i j
  have hpa := pairMoment_balance h h0 ha i j
  let G : ℝ → ℝ := fun s =>
    (4 / order d) * ((if i = j then (d : ℝ) else 0) - (d : ℝ) * rawMoment (μ s) i j)
  have hGI : IntegrableOn G (Icc 0 b) := by
    have hraw := collision_moment_integrable (Conservation.pairMoment_spec i j) h
      (le_trans ha hab)
    refine hraw.congr_fun ?_ measurableSet_Icc
    intro s hs
    let _ : IsProbabilityMeasure (μ s) := probability_at h h0 hs.1
    have hE := energy_eq h h0 hs.1
    have hc := fun k => centered_at h h0 hs.1 k
    have hp := collision_pair (h.second s hs.1) hc h.dim i j
    change collision (μ s) (fun x : Space d => x i * x j) = G s
    rw [hp]
    simp [G, hE]
  have hGIa : IntegrableOn G (Icc 0 a) :=
    hGI.mono_set (fun s hs => ⟨hs.1, le_trans hs.2 hab⟩)
  have hGIab : IntegrableOn G (Icc a b) :=
    hGI.mono_set (fun s hs => ⟨le_trans ha hs.1, hs.2⟩)
  have h0a : IntervalIntegrable G volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha).2 hGIa
  have hab' : IntervalIntegrable G volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hGIab
  have h0b : IntervalIntegrable G volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (le_trans ha hab)).2 hGI
  have hIcc (c : ℝ) (hc : 0 ≤ c) :
      (∫ s in Icc 0 c, G s) = ∫ s in 0..c, G s := by
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hc]
  have hpbG : rawMoment (μ b) i j - rawMoment (μ 0) i j = ∫ s in Icc 0 b, G s := by
    calc
      _ = ∫ s in Icc 0 b,
          (4 / order d) * ((if i = j then ∑ k, diagonal (μ s) k else 0) -
            (d : ℝ) * rawMoment (μ s) i j) := hpb
      _ = ∫ s in Icc 0 b, G s := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        simp [G, energy_eq h h0 hs.1]
  have hpaG : rawMoment (μ a) i j - rawMoment (μ 0) i j = ∫ s in Icc 0 a, G s := by
    calc
      _ = ∫ s in Icc 0 a,
          (4 / order d) * ((if i = j then ∑ k, diagonal (μ s) k else 0) -
            (d : ℝ) * rawMoment (μ s) i j) := hpa
      _ = ∫ s in Icc 0 a, G s := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        simp [G, energy_eq h h0 hs.1]
  have hpb' : rawMoment (μ b) i j - rawMoment (μ 0) i j = ∫ s in 0..b, G s :=
    hpbG.trans (hIcc b (le_trans ha hab))
  have hpa' : rawMoment (μ a) i j - rawMoment (μ 0) i j = ∫ s in 0..a, G s :=
    hpaG.trans (hIcc a ha)
  have hadd := intervalIntegral.integral_add_adjacent_intervals h0a hab'
  have hres : rawMoment (μ b) i j - rawMoment (μ a) i j = ∫ s in a..b, G s := by
    linarith
  simpa [G] using hres

theorem pairMoment_continuous (h : Weak μ) (h0 : Normalized (μ 0)) (i j : Fin d) :
    ContinuousOn (fun t => rawMoment (μ t) i j) (Ici (0 : ℝ)) := by
  intro t ht
  let B : ℝ := t + 1
  let G : ℝ → ℝ := fun s =>
    (4 / order d) * ((if i = j then (d : ℝ) else 0) -
      (d : ℝ) * rawMoment (μ s) i j)
  have ht0 : 0 ≤ t := ht
  have hB0 : 0 ≤ B := by dsimp [B]; linarith
  have htB : t ≤ B := by dsimp [B]; linarith
  have htB' : t < B := by dsimp [B]; linarith
  have hGint : IntegrableOn G (Icc 0 B) volume := by
    have hraw := collision_moment_integrable (Conservation.pairMoment_spec i j) h hB0
    refine hraw.congr_fun ?_ measurableSet_Icc
    intro s hs
    let _ : IsProbabilityMeasure (μ s) := probability_at h h0 hs.1
    have hE := energy_eq h h0 hs.1
    have hc := fun k => centered_at h h0 hs.1 k
    have hp := collision_pair (h.second s hs.1) hc h.dim i j
    change collision (μ s) (fun x : Space d => x i * x j) = G s
    rw [hp]
    simp [G, hE]
  have hF : ContinuousOn (fun x => rawMoment (μ x) i j) (Icc 0 B) := by
    have hprim := intervalIntegral.continuousOn_primitive hGint
    apply hprim.const_add (rawMoment (μ 0) i j) |>.congr
    intro x hx
    have heq := pairMoment_interval_balance h h0 le_rfl hx.1 i j
    rw [intervalIntegral.integral_of_le hx.1] at heq
    dsimp [G]
    linarith
  have hevent : Icc (0 : ℝ) B =ᶠ[𝓝 t] Ici 0 := by
    filter_upwards [Iio_mem_nhds htB'] with x hx
    simp only [mem_Icc, mem_Ici]
    constructor
    · intro hx'
      exact hx'.1
    · intro hx'
      exact ⟨hx', hx.le⟩
  exact (hF t ⟨ht, htB⟩).congr_set hevent

theorem pairMoment_hasDeriv (h : Weak μ) (h0 : Normalized (μ 0)) (i j : Fin d)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => rawMoment (μ s) i j)
      ((4 / order d) * ((if i = j then (d : ℝ) else 0) -
        (d : ℝ) * rawMoment (μ t) i j)) t := by
  let G : ℝ → ℝ := fun s =>
    (4 / order d) * ((if i = j then (d : ℝ) else 0) -
      (d : ℝ) * rawMoment (μ s) i j)
  let F : ℝ → ℝ := fun s => rawMoment (μ s) i j
  have hraw : ContinuousOn F (Ioi (0 : ℝ)) :=
    (pairMoment_continuous h h0 i j).mono Ioi_subset_Ici_self
  have hGcont : ContinuousOn G (Ioi (0 : ℝ)) := by
    dsimp [G]
    exact (continuousOn_const.sub (continuousOn_const.mul hraw)).const_mul _
  have hGI : IntegrableOn G (Icc 0 t) volume := by
    have hrawInt := collision_moment_integrable (Conservation.pairMoment_spec i j) h ht.le
    refine hrawInt.congr_fun ?_ measurableSet_Icc
    intro s hs
    let _ : IsProbabilityMeasure (μ s) := probability_at h h0 hs.1
    have hE := energy_eq h h0 hs.1
    have hc := fun k => centered_at h h0 hs.1 k
    have hp := collision_pair (h.second s hs.1) hc h.dim i j
    change collision (μ s) (fun x : Space d => x i * x j) = G s
    rw [hp]
    simp [G, hE]
  have hInt : IntervalIntegrable G volume (t/2) t := by
    have hGI' : IntegrableOn G (Icc (t/2) t) volume :=
      hGI.mono_set (fun s hs => ⟨(half_pos ht).le.trans hs.1, hs.2⟩)
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le
      (f := G) (μ := volume) (a := t/2) (b := t) (half_lt_self ht).le).2 hGI'
  have hd := intervalIntegral.integral_hasDerivAt_right hInt
    (hGcont.stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (hGcont.continuousAt (Ioi_mem_nhds ht))
  apply (hd.add_const (F (t/2))).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (half_lt_self ht)] with s hs
  have hs' : t/2 ≤ s := le_of_lt hs
  have heq := pairMoment_interval_balance h h0 (half_pos ht).le hs' i j
  dsimp [F, G]
  linarith

theorem scalar_linear_ode_solution {F : ℝ → ℝ} {A rate : ℝ}
    (hcont : ContinuousOn F (Ici (0 : ℝ)))
    (hderiv : ∀ t, 0 < t → HasDerivAt F (rate * (A - F t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    F t = A + Real.exp (-rate * t) * (F 0 - A) := by
  let H : ℝ → ℝ := fun s => Real.exp (rate * s) * (F s - A)
  have hHcont : ContinuousOn H (Ici (0 : ℝ)) := by
    have hE : ContinuousOn (fun s : ℝ => Real.exp (rate * s)) (Ici 0) := by
      simpa only [Function.comp_def, id_eq] using
        Real.continuous_exp.comp_continuousOn (continuousOn_id.const_mul rate)
    change ContinuousOn (fun s => Real.exp (rate * s) * (F s - A)) (Ici 0)
    exact hE.mul (hcont.sub continuousOn_const)
  have hHderiv (x : ℝ) (hx : 0 < x) : HasDerivAt H 0 x := by
    have hlin : HasDerivAt (fun s : ℝ => rate * s) rate x := by
      simpa using (hasDerivAt_id x).const_mul rate
    have he : HasDerivAt (fun s : ℝ => Real.exp (rate * s))
        (rate * Real.exp (rate * x)) x := by
      simpa only [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_exp (rate * x)).comp x hlin
    have hf := (hderiv x hx).sub_const A
    change HasDerivAt (fun s : ℝ => Real.exp (rate * s) * (F s - A)) 0 x
    convert he.mul hf using 1; ring1
  have hHdiff : DifferentiableOn ℝ H (Ioi (0 : ℝ)) := by
    intro x hx
    exact (hHderiv x hx).differentiableAt.differentiableWithinAt
  have hHderiv_zero : (Ioi (0 : ℝ)).EqOn (deriv H) (fun _ => 0) := by
    intro x hx
    exact (hHderiv x hx).deriv
  have hconst : ∀ x, x ∈ Ioi (0 : ℝ) → H x = H 1 := by
    intro x hx
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hHdiff
      hHderiv_zero hx (by norm_num)
  have hlim0 : Tendsto H (𝓝[>] (0 : ℝ)) (𝓝 (F 0 - A)) := by
    have hh := (hHcont 0 (by simp)).tendsto.mono_left
      (nhdsWithin_mono (0 : ℝ) Ioi_subset_Ici_self)
    simpa [H] using hh
  have hevent : H =ᶠ[𝓝[>] (0 : ℝ)] fun _ => H 1 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hconst x hx
  have hlim1 : Tendsto H (𝓝[>] (0 : ℝ)) (𝓝 (H 1)) :=
    tendsto_const_nhds.congr' hevent.symm
  have hbase : H 1 = F 0 - A := tendsto_nhds_unique hlim1 hlim0
  rcases ht.eq_or_lt with ht0 | htpos
  · subst t
    simp
  · have hval := hconst t htpos
    have hEq : Real.exp (rate * t) * (F t - A) = F 0 - A := by
      rw [← hbase]
      simpa [H] using hval
    have hexp : Real.exp (rate * t) ≠ 0 := Real.exp_ne_zero _
    have hsol : F t - A = Real.exp (-rate * t) * (F 0 - A) := by
      calc
        F t - A = (Real.exp (rate * t))⁻¹ *
            (Real.exp (rate * t) * (F t - A)) := by field_simp
        _ = Real.exp (-rate * t) * (F 0 - A) := by
          rw [hEq]
          congr 1
          rw [neg_mul]
          exact (Real.exp_neg (rate * t)).symm
    linarith

theorem pairMoment_explicit (h : Weak μ) (h0 : Normalized (μ 0))
    {t : ℝ} (ht : 0 ≤ t) (i j : Fin d) :
    rawMoment (μ t) i j =
      if i = j then
        1 + Real.exp (-(4 * (d : ℝ) / order d) * t) * (rawMoment (μ 0) i i - 1)
      else Real.exp (-(4 * (d : ℝ) / order d) * t) * rawMoment (μ 0) i j := by
  let rate : ℝ := 4 * (d : ℝ) / order d
  by_cases hij : i = j
  · subst j
    have hcont := pairMoment_continuous h h0 i i
    have hode : ∀ s, 0 < s → HasDerivAt (fun u => rawMoment (μ u) i i)
        (rate * (1 - rawMoment (μ s) i i)) s := by
      intro s hs
      convert pairMoment_hasDeriv h h0 i i hs using 1;
        simp [rate, order]; ring1
    have hsol := scalar_linear_ode_solution hcont hode ht
    simpa [rate] using hsol
  · have hcont := pairMoment_continuous h h0 i j
    have hode : ∀ s, 0 < s → HasDerivAt (fun u => rawMoment (μ u) i j)
        (rate * (0 - rawMoment (μ s) i j)) s := by
      intro s hs
      convert pairMoment_hasDeriv h h0 i j hs using 1;
        simp [rate, hij, order]; ring1
    have hsol := scalar_linear_ode_solution (A := 0) hcont hode ht
    simpa [rate, hij] using hsol

theorem momentFlow (h : Weak μ) (h0 : Standard (μ 0)) : MomentFlow μ := by
  have hnormal : NormalizedWeak μ := by
    refine ⟨h, ?_⟩
    intro t ht
    refine ⟨h.second t ht, probability_at h h0.normalized ht,
      (fun i => centered_at h h0.normalized ht i), ?_, energy_eq h h0.normalized ht⟩
    intro i j hij
    have hpair := pairMoment_explicit h h0.normalized ht i j
    rw [ite_eq_right hij] at hpair
    simpa [h0.diagonalized i j hij] using hpair
  refine ⟨hnormal, ?_, ?_⟩
  · intro i
    have hcont := pairMoment_continuous h h0.normalized i i
    change ContinuousOn
      (fun t => ((d : ℝ) - rawMoment (μ t) i i) / order d) (Ici 0)
    exact (continuousOn_const.sub hcont).div_const (order d)
  · intro i t ht
    have hdiag := pairMoment_hasDeriv h h0.normalized i i ht
    have hcoef := (hdiag.const_sub (d : ℝ)).div_const (order d)
    have hfun : (fun s => diffusivity (μ s) i) =
        (fun s => ((d : ℝ) - rawMoment (μ s) i i) / order d) := rfl
    rw [hfun]
    convert hcoef using 1
    simp [driftRate, diffusivity, diagonal, order]
    have hq : (d : ℝ) - 1 ≠ 0 := ne_of_gt (order_pos h.dim)
    field_simp [hq]
    ring1

end
end Landau.Velocity.HighMoments

namespace Landau.Velocity.Weak

theorem mass_eq {d : ℕ} {ν : Curve d} (h : Weak ν) {t : ℝ} (ht : 0 ≤ t) :
    mass (ν t) = mass (ν 0) := Conservation.mass_eq h ht

theorem firstMoment_eq {d : ℕ} {ν : Curve d} (h : Weak ν) {t : ℝ}
    (ht : 0 ≤ t) (i : Fin d) : firstMoment (ν t) i = firstMoment (ν 0) i :=
  Conservation.firstMoment_eq h ht i

theorem momentFlow {d : ℕ} {ν : Curve d} (h : Weak ν) (h0 : Standard (ν 0)) :
    MomentFlow ν := HighMoments.momentFlow h h0

end Landau.Velocity.Weak
