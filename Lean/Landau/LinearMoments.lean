module

public import Landau.LinearLaw
public import Landau.Conservation
public import Landau.HighMoments

@[expose] public section

namespace Landau.Velocity.LinearMoments

open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {d : ℕ} {ν : Curve d} {M : ℝ → Fin d → ℝ}

private theorem probability_finite {μ : Measure (Space d)}
    (hp : IsProbabilityMeasure μ) : IsFiniteMeasure μ := by
  constructor
  rw [hp.measure_univ]
  exact ENNReal.one_lt_top

def rhs (p : Space d → ℝ) (t : ℝ) := pairing (ν t) (backward (M t) p)

lemma backward_cutMoment_bound {p : Space d → ℝ}
    (hp : Conservation.PolynomialMoment p) (hd : 2 ≤ d)
    (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hb₁ : ∀ y : ℝ, |deriv (bump : ℝ → ℝ) y| ≤ C₁)
    (hb₂ : ∀ y : ℝ, |deriv (deriv (bump : ℝ → ℝ)) y| ≤ C₂)
    (m : Fin d → ℝ) (hm : ∀ i, |m i| ≤ 2) (n : ℕ) (x : Space d) :
    |backward m (Conservation.cutMoment p n) x| ≤
      (2 * (d : ℝ)^2 * (2 + 54*C₁ + 24*C₂) + 4*(d:ℝ)*(2+6*C₁)) *
        (1 + r2 x) := by
  have hG := Conservation.cutMoment_gradient_bound hp C₁ hC₁ hb₁ n
  have hH := Conservation.cutMoment_hessian_bound hp C₁ C₂ hC₁ hC₂ hb₁ hb₂ n
  have hq : 1 ≤ order d := by
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    unfold order
    linarith
  have hR : 0 ≤ r2 x := r2_nonneg x
  have hs : 0 ≤ Real.sqrt (r2 x) := Real.sqrt_nonneg _
  have hcoord (i : Fin d) : |x i| ≤ Real.sqrt (r2 x) :=
    Conservation.coordinate_abs_le_sqrt_r2 x i
  have hroot : Real.sqrt (r2 x) * (1 + Real.sqrt (r2 x)) ≤ 2 * (1 + r2 x) := by
    nlinarith [Real.sq_sqrt hR]
  rw [backward_expansion m x hd (Conservation.smooth_cutMoment hp n)]
  let H : ℝ := 2 + 54*C₁ + 24*C₂
  let G : ℝ := 2 + 6*C₁
  have hHnon : 0 ≤ H := by dsimp [H]; positivity
  have hGnon : 0 ≤ G := by dsimp [G]; positivity
  have hmain :
      |∑ i, ∑ j, (tensor x i j + if i = j then m i else 0) *
        D i (D j (Conservation.cutMoment p n)) x| ≤
        (2 * (d:ℝ)^2 * H) * (1 + r2 x) := by
    calc
      _ ≤ ∑ i, ∑ j,
          |(tensor x i j + if i = j then m i else 0) *
            D i (D j (Conservation.cutMoment p n)) x| := by
              exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ =>
                Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, (2 * (r2 x) + 2) * H := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul]
        have ht := Conservation.tensor_bound hd x i j
        have hcoeff : |tensor x i j + (if i = j then m i else 0)| ≤ 2*r2 x + 2 := by
          calc
            _ ≤ |tensor x i j| + |if i = j then m i else 0| := abs_add_le _ _
            _ ≤ 2*r2 x + 2 := by
              apply add_le_add ht
              by_cases hij : i = j
              · subst j
                simpa using hm i
              · simp [hij]
        exact mul_le_mul hcoeff (hH i j x) (abs_nonneg _) (by positivity)
      _ = (2 * (d:ℝ)^2 * H) * (1 + r2 x) := by
        simp [H, Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hdrift :
      |2 * ∑ i, x i * D i (Conservation.cutMoment p n) x| ≤
        (4 * (d:ℝ) * G) * (1 + r2 x) := by
    calc
      _ ≤ 2 * ∑ i, |x i * D i (Conservation.cutMoment p n) x| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
      _ ≤ 2 * ∑ i, (2 * (1 + r2 x)) * G := by
        apply mul_le_mul_of_nonneg_left
        · apply Finset.sum_le_sum
          intro i hi
          rw [abs_mul]
          calc
            |x i| * |D i (Conservation.cutMoment p n) x| ≤
                Real.sqrt (r2 x) * (G * (1 + Real.sqrt (r2 x))) :=
              mul_le_mul (hcoord i) (hG i x) (abs_nonneg _) (by positivity)
            _ = G * (Real.sqrt (r2 x) * (1 + Real.sqrt (r2 x))) := by ring
            _ ≤ 2 * (1 + r2 x) * G := by
              calc
                _ ≤ G * (2 * (1 + r2 x)) := mul_le_mul_of_nonneg_left hroot hGnon
                _ = 2 * (1 + r2 x) * G := by ring
        · norm_num
      _ = (4 * (d:ℝ) * G) * (1 + r2 x) := by
        simp [G, Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
        ring
  have htotal :
      |(∑ i, ∑ j, (tensor x i j + if i = j then m i else 0) *
          D i (D j (Conservation.cutMoment p n)) x) -
          2 * ∑ i, x i * D i (Conservation.cutMoment p n) x| ≤
        (2 * (d:ℝ)^2 * H + 4*(d:ℝ)*G) * (1+r2 x) := by
    calc
      _ ≤ |∑ i, ∑ j, (tensor x i j + if i = j then m i else 0) *
            D i (D j (Conservation.cutMoment p n)) x| +
          |2 * ∑ i, x i * D i (Conservation.cutMoment p n) x| := by
        calc
          _ = |(∑ i, ∑ j, (tensor x i j + if i = j then m i else 0) *
              D i (D j (Conservation.cutMoment p n)) x) +
              -(2 * ∑ i, x i * D i (Conservation.cutMoment p n) x)| := by congr 1
          _ ≤ _ := abs_add_le _ _
          _ = _ := by rw [abs_neg]
      _ ≤ _ := by linarith [hmain, hdrift]
  simpa [H,G] using htotal

lemma backward_cutMoment_tendsto {p : Space d → ℝ}
    (hp : Conservation.PolynomialMoment p) (hd : 2 ≤ d)
    (m : Fin d → ℝ) (x : Space d) :
    Tendsto (fun n => backward m (Conservation.cutMoment p n) x) atTop
      (𝓝 (backward m p x)) := by
  have heq : (fun n => backward m (Conservation.cutMoment p n) x) = fun n =>
      (∑ i, ∑ j, (tensor x i j + if i = j then m i else 0) *
        D i (D j (Conservation.cutMoment p n)) x) -
        2 * ∑ i, x i * D i (Conservation.cutMoment p n) x := by
    funext n
    exact backward_expansion m x hd (Conservation.smooth_cutMoment hp n)
  rw [heq]
  have hH (i j : Fin d) : Tendsto
      (fun n => (tensor x i j + if i = j then m i else 0) *
        D i (D j (Conservation.cutMoment p n)) x) atTop
      (𝓝 ((tensor x i j + if i = j then m i else 0) * D i (D j p) x)) := by
    simpa using (Conservation.D2_cutMoment_limit hp i j x).const_mul
      (tensor x i j + if i = j then m i else 0)
  have hrow (i : Fin d) : Tendsto
      (fun n => ∑ j, (tensor x i j + if i = j then m i else 0) *
        D i (D j (Conservation.cutMoment p n)) x) atTop
      (𝓝 (∑ j, (tensor x i j + if i = j then m i else 0) * D i (D j p) x)) :=
    Conservation.finite_sum_tendsto Finset.univ
      (fun n j => (tensor x i j + if i = j then m i else 0) *
        D i (D j (Conservation.cutMoment p n)) x)
      (fun j => (tensor x i j + if i = j then m i else 0) * D i (D j p) x)
      (fun j hj => hH i j)
  have hHsum : Tendsto
      (fun n => ∑ i, ∑ j, (tensor x i j + if i = j then m i else 0) *
        D i (D j (Conservation.cutMoment p n)) x) atTop
      (𝓝 (∑ i, ∑ j, (tensor x i j + if i = j then m i else 0) * D i (D j p) x)) :=
    Conservation.finite_sum_tendsto Finset.univ
      (fun n i => ∑ j, (tensor x i j + if i = j then m i else 0) *
        D i (D j (Conservation.cutMoment p n)) x)
      (fun i => ∑ j, (tensor x i j + if i = j then m i else 0) * D i (D j p) x)
      (fun i hi => hrow i)
  have hD (i : Fin d) : Tendsto
      (fun n => x i * D i (Conservation.cutMoment p n) x) atTop
      (𝓝 (x i * D i p x)) := by
    simpa using (Conservation.D_cutMoment_limit hp i x).const_mul (x i)
  have hDsum : Tendsto (fun n => ∑ i, x i * D i (Conservation.cutMoment p n) x) atTop
      (𝓝 (∑ i, x i * D i p x)) :=
    Conservation.finite_sum_tendsto Finset.univ
      (fun n i => x i * D i (Conservation.cutMoment p n) x)
      (fun i => x i * D i p x) (fun i hi => hD i)
  have hfinal := hHsum.sub (hDsum.const_mul 2)
  rw [backward_expansion m x hd hp.smooth]
  exact hfinal

lemma backward_pairing_cutMoment_tendsto {p : Space d → ℝ}
    (hp : Conservation.PolynomialMoment p) (hd : 2 ≤ d)
    (μ : Measure (Space d)) (hm : IsFiniteMeasure μ) (hm2 : SecondMoments μ)
    (m : Fin d → ℝ) (hM : ∀ i, |m i| ≤ 2) :
    Tendsto (fun n => pairing μ (backward m (Conservation.cutMoment p n))) atTop
      (𝓝 (pairing μ (backward m p))) := by
  obtain ⟨C₁,C₂,hC₁,hC₂,hb₁,hb₂⟩ := Conservation.bump_first_second_bounds
  let K : ℝ := 2*(d:ℝ)^2*(2+54*C₁+24*C₂) + 4*(d:ℝ)*(2+6*C₁)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let B : Space d → ℝ := fun x => K * (1+r2 x)
  have hB : Integrable B μ := by
    have h1 : Integrable (fun _ : Space d => (1:ℝ)) μ := integrable_const _
    have h2 : Integrable (r2 (d := d)) μ := hm2.total.integrable
    simpa [B, Pi.add_apply, mul_add] using (h1.add h2).const_mul K
  have hFn : ∀ n, AEStronglyMeasurable
      (fun x => backward m (Conservation.cutMoment p n) x) μ := by
    intro n
    exact (smooth_backward m (Conservation.smooth_cutMoment hp n)).continuous.aestronglyMeasurable
  have hbound : ∀ n, ∀ᵐ x ∂μ,
      ‖backward m (Conservation.cutMoment p n) x‖ ≤ B x := by
    intro n
    filter_upwards [] with x
    rw [Real.norm_eq_abs]
    exact backward_cutMoment_bound hp hd C₁ C₂ hC₁ hC₂ hb₁ hb₂ m hM n x
  have hlim : ∀ᵐ x ∂μ, Tendsto
      (fun n => backward m (Conservation.cutMoment p n) x) atTop
        (𝓝 (backward m p x)) := by
    filter_upwards [] with x
    exact backward_cutMoment_tendsto hp hd m x
  simpa [pairing] using tendsto_integral_of_dominated_convergence B hFn hB hbound hlim

theorem balance {p : Space d → ℝ} (hp : Conservation.PolynomialMoment p)
    (h : LinearLaw M ν) (hd : 2 ≤ d)
    (hM : ∀ i t, 0 ≤ t → |M t i| ≤ 2) {b : ℝ} (hb : 0 ≤ b) :
    pairing (ν b) p - pairing (ν 0) p =
      ∫ t in Icc 0 b, pairing (ν t) (backward (M t) p) := by
  obtain ⟨C₁,C₂,hC₁,hC₂,hb₁,hb₂⟩ := Conservation.bump_first_second_bounds
  let H : ℝ := 2+54*C₁+24*C₂
  let G : ℝ := 2+6*C₁
  let K : ℝ := 2*(d:ℝ)^2*H+4*(d:ℝ)*G
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨C,hC⟩ := h.bounded b hb
  have hC0 : 0 ≤ C := by
    have hsecond := h.second 0 le_rfl
    have hnon : 0 ≤ ∫ x, r2 x ∂ν 0 := integral_nonneg fun x => r2_nonneg x
    have := hC 0 ⟨le_rfl,hb⟩
    linarith
  let B : ℝ := K*(1+C)
  have hB : 0 ≤ B := mul_nonneg hK (by linarith)
  let F : ℕ → ℝ → ℝ := fun n t =>
    pairing (ν t) (backward (M t) (Conservation.cutMoment p n))
  have hFmeas (n : ℕ) : AEStronglyMeasurable (F n)
      (volume.restrict (Icc 0 b)) := by
    let φ := Conservation.cutMoment p n
    have hFc : ContinuousOn (fun t => pairing (ν t) φ) (Ici (0:ℝ)) := by
      exact h.cont φ (Conservation.smooth_cutMoment hp n).continuous
        (Conservation.compact_cutMoment p n)
    have heq (t : ℝ) : F n t =
        pairing (ν t) (backward (M t) φ) := rfl
    exact ((h.equation φ (Conservation.smooth_cutMoment hp n)
      (Conservation.compact_cutMoment p n)).measurable hFc).congr
      (ae_of_all _ fun t => (heq t).symm)
  have hFnBound (n : ℕ) : ∀ t ∈ Icc 0 b, ‖F n t‖ ≤ B := by
    intro t ht
    have : IsProbabilityMeasure (ν t) := h.prob t ht.1
    have hsecond := h.second t ht.1
    have hfnInt : Integrable (fun x => backward (M t) (Conservation.cutMoment p n) x) (ν t) :=
      (smooth_backward (M t) (Conservation.smooth_cutMoment hp n)).continuous.integrable_of_hasCompactSupport
        (compact_backward (M t) (Conservation.compact_cutMoment p n))
    have hdom : Integrable (fun x : Space d => K*(1+r2 x)) (ν t) := by
      have hconst : Integrable (fun _ : Space d => (1:ℝ)) (ν t) := integrable_const _
      simpa [Pi.add_apply, mul_add] using (hconst.add hsecond.total.integrable).const_mul K
    have hpoint : ∀ x, ‖backward (M t) (Conservation.cutMoment p n) x‖ ≤ K*(1+r2 x) := by
      intro x
      rw [Real.norm_eq_abs]
      exact backward_cutMoment_bound hp hd C₁ C₂ hC₁ hC₂ hb₁ hb₂ (M t)
        (fun i => hM i t ht.1) n x
    change ‖∫ x, backward (M t) (Conservation.cutMoment p n) x ∂ν t‖ ≤ B
    have hnorm := norm_integral_le_integral_norm
      (μ := ν t) (fun x => backward (M t) (Conservation.cutMoment p n) x)
    calc
      ‖F n t‖ ≤ ∫ x, ‖backward (M t) (Conservation.cutMoment p n) x‖ ∂ν t := hnorm
      _ ≤ ∫ x, K*(1+r2 x) ∂ν t := integral_mono_ae hfnInt.norm hdom (ae_of_all _ hpoint)
      _ = K*(1+∫ x, r2 x ∂ν t) := by
        rw [integral_const_mul, integral_add (integrable_const 1) hsecond.total.integrable]
        simp [Measure.real_def]
      _ ≤ B := by
        dsimp [B]
        exact mul_le_mul_of_nonneg_left (by linarith [hC t ht]) hK
  have hTendsto : Tendsto (fun n => ∫ t in Icc 0 b, F n t) atTop
      (𝓝 (∫ t in Icc 0 b, pairing (ν t) (backward (M t) p))) := by
    apply tendsto_integral_of_dominated_convergence (μ := volume.restrict (Icc 0 b))
      (fun _ : ℝ => B)
    · exact hFmeas
    · exact integrableOn_const
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simpa [Real.norm_eq_abs,F] using hFnBound n t ht
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact backward_pairing_cutMoment_tendsto hp hd (ν t)
        (probability_finite (h.prob t ht.1))
        (h.second t ht.1) (M t) (fun i => hM i t ht.1)
  have hbalance (n : ℕ) :
      pairing (ν b) (Conservation.cutMoment p n) -
        pairing (ν 0) (Conservation.cutMoment p n) = ∫ t in Icc 0 b, F n t := by
    let φ := Conservation.cutMoment p n
    have hFc : ContinuousOn (fun t => pairing (ν t) φ) (Ici (0:ℝ)) := by
      exact h.cont φ (Conservation.smooth_cutMoment hp n).continuous
        (Conservation.compact_cutMoment p n)
    have hEq := h.equation φ (Conservation.smooth_cutMoment hp n)
      (Conservation.compact_cutMoment p n)
    have hGint : IntegrableOn (fun t => pairing (ν t) (backward (M t) φ)) (Icc 0 b) := by
      apply hEq.integrable_bound hFc
      intro t ht
      have hnorm := hFnBound n t ht
      simpa [F,Real.norm_eq_abs] using hnorm
    have hbalance' := hEq.balance_zero hFc hb hGint
    simpa only [F,φ] using hbalance'
  have hEndB := Conservation.pairing_cutMoment_tendsto hp (ν b)
    (probability_finite (h.prob b hb)) (h.second b hb)
  have hEnd0 := Conservation.pairing_cutMoment_tendsto hp (ν 0)
    (probability_finite (h.prob 0 le_rfl)) (h.second 0 le_rfl)
  have hEnds : Tendsto
      (fun n => pairing (ν b) (Conservation.cutMoment p n) -
        pairing (ν 0) (Conservation.cutMoment p n)) atTop (𝓝 (pairing (ν b) p-pairing (ν 0) p)) :=
    hEndB.sub hEnd0
  have hInts : Tendsto (fun n => ∫ t in Icc 0 b, F n t) atTop
      (𝓝 (∫ t in Icc 0 b, pairing (ν t) (backward (M t) p))) := hTendsto
  have heqLimit : Tendsto
      (fun n => pairing (ν b) (Conservation.cutMoment p n) -
        pairing (ν 0) (Conservation.cutMoment p n)) atTop
      (𝓝 (∫ t in Icc 0 b, pairing (ν t) (backward (M t) p))) :=
    hInts.congr' (Eventually.of_forall fun n => (hbalance n).symm)
  exact tendsto_nhds_unique hEnds heqLimit

theorem rhs_integrable {p : Space d → ℝ} (hp : Conservation.PolynomialMoment p)
    (h : LinearLaw M ν) (hd : 2 ≤ d)
    (hM : ∀ i t, 0 ≤ t → |M t i| ≤ 2) {b : ℝ} (hb : 0 ≤ b) :
    IntegrableOn (rhs (ν := ν) (M := M) p) (Icc 0 b) := by
  obtain ⟨C₁,C₂,hC₁,hC₂,hb₁,hb₂⟩ := Conservation.bump_first_second_bounds
  let K : ℝ := 2*(d:ℝ)^2*(2+54*C₁+24*C₂) + 4*(d:ℝ)*(2+6*C₁)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨C,hC⟩ := h.bounded b hb
  have hC0 : 0 ≤ C := by
    have hnon : 0 ≤ ∫ x, r2 x ∂ν 0 := integral_nonneg fun x => r2_nonneg x
    linarith [hC 0 ⟨le_rfl,hb⟩]
  let B : ℝ := K*(1+C)
  have hB : 0 ≤ B := mul_nonneg hK (by linarith)
  let Fn : ℕ → ℝ → ℝ := fun n t =>
    pairing (ν t) (backward (M t) (Conservation.cutMoment p n))
  have hmeas (n : ℕ) : AEStronglyMeasurable (Fn n)
      (volume.restrict (Icc 0 b)) := by
    let φ := Conservation.cutMoment p n
    have hFc : ContinuousOn (fun t => pairing (ν t) φ) (Ici (0:ℝ)) := by
      exact h.cont φ (Conservation.smooth_cutMoment hp n).continuous
        (Conservation.compact_cutMoment p n)
    exact (h.equation φ (Conservation.smooth_cutMoment hp n)
      (Conservation.compact_cutMoment p n)).measurable hFc
  have hbound (n : ℕ) : ∀ t ∈ Icc 0 b, ‖Fn n t‖ ≤ B := by
    intro t ht
    have : IsProbabilityMeasure (ν t) := h.prob t ht.1
    have hsecond := h.second t ht.1
    have hfnInt : Integrable (fun x => backward (M t) (Conservation.cutMoment p n) x) (ν t) :=
      (smooth_backward (M t) (Conservation.smooth_cutMoment hp n)).continuous.integrable_of_hasCompactSupport
        (compact_backward (M t) (Conservation.compact_cutMoment p n))
    have hdom : Integrable (fun x : Space d => K*(1+r2 x)) (ν t) := by
      have hconst : Integrable (fun _ : Space d => (1:ℝ)) (ν t) := integrable_const _
      simpa [Pi.add_apply, mul_add] using (hconst.add hsecond.total.integrable).const_mul K
    have hpoint : ∀ x, ‖backward (M t) (Conservation.cutMoment p n) x‖ ≤ K*(1+r2 x) := by
      intro x
      rw [Real.norm_eq_abs]
      exact backward_cutMoment_bound hp hd C₁ C₂ hC₁ hC₂ hb₁ hb₂ (M t)
        (fun i => hM i t ht.1) n x
    change ‖∫ x, backward (M t) (Conservation.cutMoment p n) x ∂ν t‖ ≤ B
    calc
      _ ≤ ∫ x, ‖backward (M t) (Conservation.cutMoment p n) x‖ ∂ν t :=
        norm_integral_le_integral_norm (μ := ν t) _
      _ ≤ ∫ x, K*(1+r2 x) ∂ν t := integral_mono_ae hfnInt.norm hdom (ae_of_all _ hpoint)
      _ = K*(1+∫ x, r2 x ∂ν t) := by
        rw [integral_const_mul, integral_add (integrable_const 1) hsecond.total.integrable]
        simp [Measure.real_def]
      _ ≤ B := by
        dsimp [B]
        exact mul_le_mul_of_nonneg_left (by linarith [hC t ht]) hK
  have hlim : ∀ᵐ t ∂volume.restrict (Icc 0 b),
      Tendsto (fun n => Fn n t) atTop (𝓝 (rhs (ν := ν) (M := M) p t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact backward_pairing_cutMoment_tendsto hp hd (ν t)
      (probability_finite (h.prob t ht.1)) (h.second t ht.1) (M t)
      (fun i => hM i t ht.1)
  have hGmeas : AEStronglyMeasurable (rhs (ν := ν) (M := M) p)
      (volume.restrict (Icc 0 b)) := aestronglyMeasurable_of_tendsto_ae atTop
        (fun n => hmeas n) hlim
  have hCint : IntegrableOn (fun _ : ℝ => B) (Icc 0 b) := integrableOn_const
  apply hCint.mono' hGmeas
  filter_upwards [hlim, ae_restrict_mem measurableSet_Icc] with t htlim ht
  have hseq : ∀ n, ‖Fn n t‖ ≤ B := fun n => hbound n t ht
  exact le_of_tendsto (htlim.norm) (Eventually.of_forall hseq)

theorem interval_balance {p : Space d → ℝ} (hp : Conservation.PolynomialMoment p)
    (h : LinearLaw M ν) (hd : 2 ≤ d)
    (hM : ∀ i t, 0 ≤ t → |M t i| ≤ 2)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairing (ν b) p - pairing (ν a) p =
      ∫ t in a..b, rhs (ν := ν) (M := M) p t := by
  have hpb := balance hp h hd hM (le_trans ha hab)
  have hpa := balance hp h hd hM ha
  have hGI : IntegrableOn (rhs (ν := ν) (M := M) p) (Icc 0 b) :=
    rhs_integrable hp h hd hM (le_trans ha hab)
  have hGIa : IntegrableOn (rhs (ν := ν) (M := M) p) (Icc 0 a) :=
    hGI.mono_set (fun _ ht => ⟨ht.1, le_trans ht.2 hab⟩)
  have hGIab : IntegrableOn (rhs (ν := ν) (M := M) p) (Icc a b) :=
    hGI.mono_set (fun _ ht => ⟨le_trans ha ht.1, ht.2⟩)
  have h0a : IntervalIntegrable (rhs (ν := ν) (M := M) p) volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha).2 hGIa
  have hab' : IntervalIntegrable (rhs (ν := ν) (M := M) p) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hGIab
  have h0b : IntervalIntegrable (rhs (ν := ν) (M := M) p) volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (le_trans ha hab)).2 hGI
  have hIcc (c : ℝ) (hc : 0 ≤ c) :
      (∫ t in Icc 0 c, rhs (ν := ν) (M := M) p t) =
        ∫ t in 0..c, rhs (ν := ν) (M := M) p t := by
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hc]
  have hpb' : pairing (ν b) p - pairing (ν 0) p =
      ∫ t in 0..b, rhs (ν := ν) (M := M) p t := hpb.trans (hIcc b (le_trans ha hab))
  have hpa' : pairing (ν a) p - pairing (ν 0) p =
      ∫ t in 0..a, rhs (ν := ν) (M := M) p t := hpa.trans (hIcc a ha)
  have hadd := intervalIntegral.integral_add_adjacent_intervals h0a hab'
  have hresult : pairing (ν b) p - pairing (ν a) p =
      ∫ t in a..b, rhs (ν := ν) (M := M) p t := by linarith
  exact hresult

theorem moment_continuous {p : Space d → ℝ} (hp : Conservation.PolynomialMoment p)
    (h : LinearLaw M ν) (hd : 2 ≤ d)
    (hM : ∀ i t, 0 ≤ t → |M t i| ≤ 2) :
    ContinuousOn (fun t => pairing (ν t) p) (Ici (0 : ℝ)) := by
  intro t ht
  let B : ℝ := t+1
  have ht0 : 0 ≤ t := ht
  have hB0 : 0 ≤ B := by dsimp [B]; linarith
  have htB : t ≤ B := by dsimp [B]; linarith
  have htB' : t < B := by dsimp [B]; linarith
  have hGI : IntegrableOn (rhs (ν := ν) (M := M) p) (Icc 0 B) :=
    rhs_integrable hp h hd hM hB0
  have hF : ContinuousOn (fun x => pairing (ν x) p) (Icc 0 B) := by
    have hprim := intervalIntegral.continuousOn_primitive hGI
    apply hprim.const_add (pairing (ν 0) p) |>.congr
    intro x hx
    have heq := interval_balance hp h hd hM le_rfl hx.1
    rw [intervalIntegral.integral_of_le hx.1] at heq
    dsimp [rhs] at heq
    change pairing (ν x) p = pairing (ν 0) p +
      ∫ s in Ioc 0 x, pairing (ν s) (backward (M s) p)
    linarith
  have hevent : Icc (0 : ℝ) B =ᶠ[𝓝 t] Ici 0 := by
    filter_upwards [Iio_mem_nhds htB'] with x hx
    simp only [mem_Icc, mem_Ici]
    constructor
    · intro hx'
      exact hx'.1
    · intro hx'
      exact ⟨hx', hx.le⟩
  exact (hF t ⟨ht,htB⟩).congr_set hevent

theorem moment_deriv {p : Space d → ℝ} (hp : Conservation.PolynomialMoment p)
    (h : LinearLaw M ν) (hd : 2 ≤ d)
    (hM : ∀ i t, 0 ≤ t → |M t i| ≤ 2)
    (hGcont : ContinuousOn (rhs (ν := ν) (M := M) p) (Ioi (0 : ℝ)))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => pairing (ν s) p) (rhs (ν := ν) (M := M) p t) t := by
  have ht' := half_lt_self ht
  have hGI := rhs_integrable hp h hd hM ht.le
  have hGI' : IntegrableOn (rhs (ν := ν) (M := M) p) (Icc (t/2) t) :=
    hGI.mono_set (fun s hs => ⟨(half_pos ht).le.trans hs.1,hs.2⟩)
  have hInt : IntervalIntegrable (rhs (ν := ν) (M := M) p) volume (t/2) t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht'.le).2 hGI'
  have hd' := intervalIntegral.integral_hasDerivAt_right hInt
    (hGcont.stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (hGcont.continuousAt (Ioi_mem_nhds ht))
  apply (hd'.add_const (pairing (ν (t/2)) p)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht'] with s hs
  have hs' : t/2 ≤ s := le_of_lt hs
  have heq := interval_balance hp h hd hM (half_pos ht).le hs'
  dsimp [rhs] at heq
  have heq' : pairing (ν s) p = pairing (ν (t/2)) p +
      ∫ u in t/2..s, rhs (ν := ν) (M := M) p u := by
    dsimp [rhs]
    linarith
  simpa [add_comm] using heq'

lemma backward_coordinate (hd : 2 ≤ d) (m : Fin d → ℝ) (i : Fin d) (x : Space d) :
    backward m (Conservation.coordinateMoment i) x = -2*x i := by
  change backward m (fun y : Space d => y i) x = -2*x i
  have hD (j : Fin d) : D j (fun y : Space d => y i) = fun _ => (if j = i then 1 else 0 : ℝ) := by
    funext y
    exact D_coord j i y
  rw [backward_expansion m x hd (contDiff_apply ℝ (fun _ : Fin d => ℝ) i)]
  simp [hD, D_const]

lemma backward_pairMoment (hd : 2 ≤ d) (m : Fin d → ℝ)
    (i j : Fin d) (x : Space d) :
    backward m (Conservation.pairMoment i j) x =
      2*tensor x i j + 2*(if i = j then m i else 0) - 4*(x i*x j) := by
  rw [backward_expansion m x hd (Conservation.pairMoment_spec i j).smooth]
  simp_rw [Conservation.D2_pairMoment, Conservation.D_pairMoment]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, ite_mul,
    zero_mul, mul_zero, one_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [tensor]
  by_cases hij : i = j
  · subst j
    simp
    ring
  · simp [hij, Ne.symm hij]
    ring

lemma backward_r2 (hd : 2 ≤ d) (m : Fin d → ℝ) (x : Space d) :
    backward m (r2 (d := d)) x = 2*(∑ i, m i) - 2*r2 x := by
  have hr2 := Landau.Velocity.HighMoments.r2_polynomialMoment (d := d)
  rw [backward_expansion m x hd hr2.smooth]
  have hinner (a : Fin d) :
      (∑ j, (tensor x a j + if a = j then m a else 0) *
        (2 * (if a = j then 1 else 0 : ℝ))) = 2*(tensor x a a + m a) := by
    rw [Finset.sum_eq_single a]
    · simp only [ite_true, mul_one]
      ring
    · intro b hb hba
      simp [Ne.symm hba]
    · intro ha
      exact (ha (Finset.mem_univ a)).elim
  have hdiag : (∑ i_1, ∑ j, (tensor x i_1 j + if i_1 = j then m i_1 else 0) *
      D i_1 (D j (r2 (d := d))) x) = 2*∑ i, m i + 2*∑ i, tensor x i i := by
    calc
      _ = ∑ i, 2*(tensor x i i + m i) := by
        apply Finset.sum_congr rfl
        intro i hi
        simpa [Landau.Velocity.HighMoments.D2_r2] using hinner i
      _ = ∑ i, (2*tensor x i i + 2*m i) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = (∑ i, 2*tensor x i i) + (∑ i, 2*m i) := Finset.sum_add_distrib
      _ = 2*∑ i, tensor x i i + 2*∑ i, m i := by rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = 2*∑ i, m i + 2*∑ i, tensor x i i := by ring
  have hsum : ∑ i, tensor x i i = r2 x :=
    Landau.Velocity.HighMoments.sum_tensor_diag hd x
  have hdrift : (∑ i, x i * D i (r2 (d := d)) x) = 2*r2 x := by
    simp_rw [D_r2]
    calc
      _ = ∑ i, 2*(x i)^2 := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = 2*∑ i, (x i)^2 := by rw [← Finset.mul_sum]
      _ = 2*r2 x := by rfl
  rw [hdiag, hsum, hdrift]
  ring

theorem rhs_coordinate (h : LinearLaw M ν) (hd : 2 ≤ d) (i : Fin d)
    {t : ℝ} (ht : 0 ≤ t) :
    rhs (ν := ν) (M := M) (Conservation.coordinateMoment i) t =
      -2*firstMoment (ν t) i := by
  have : IsProbabilityMeasure (ν t) := h.prob t ht
  have hm := (h.second t ht).mean_coord i
  have hc := hm.scale (-2)
  have he : (fun x : Space d => backward (M t) (Conservation.coordinateMoment i) x) =
      (fun x => -2*x i) := funext fun x => backward_coordinate hd (M t) i x
  have hback : Mean (ν t) (-2*firstMoment (ν t) i)
      (fun x => backward (M t) (Conservation.coordinateMoment i) x) :=
    hc.congr (fun x => (congrFun he x).symm)
  change ∫ x, backward (M t) (Conservation.coordinateMoment i) x ∂ν t = _
  simpa [firstMoment] using hback.value

theorem rhs_r2 (h : LinearLaw M ν) (hd : 2 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    rhs (ν := ν) (M := M) (r2 (d := d)) t =
      2*(∑ i, M t i) - 2*(∑ i, diagonal (ν t) i) := by
  have : IsProbabilityMeasure (ν t) := h.prob t ht
  let hm := h.second t ht
  have htrace := hm.total
  have hconst : Mean (ν t) (2*(∑ i, M t i)) (fun _ => 2*(∑ i, M t i)) :=
    Mean.const _
  have henergy : Mean (ν t) (∑ i, diagonal (ν t) i) (r2 (d := d)) := htrace
  have hmean := hconst.sub (henergy.scale 2)
  have he : (fun x : Space d => backward (M t) (r2 (d := d)) x) =
      (fun x => 2*(∑ i, M t i) - 2*r2 x) := funext fun x => backward_r2 hd (M t) x
  have hback := hmean.congr (fun x => (congrFun he x).symm)
  change ∫ x, backward (M t) (r2 (d := d)) x ∂ν t = _
  simpa using hback.value

theorem rhs_pairMoment (h : LinearLaw M ν) (hd : 2 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (i j : Fin d) :
    rhs (ν := ν) (M := M) (Conservation.pairMoment i j) t =
      2*(if i = j then M t i else 0) +
        (2/order d)*((if i = j then ∑ k, diagonal (ν t) k else 0) -
          rawMoment (ν t) i j) - 4*rawMoment (ν t) i j := by
  have : IsProbabilityMeasure (ν t) := h.prob t ht
  let hm := h.second t ht
  let S : ℝ := ∑ k, diagonal (ν t) k
  have htrace : Mean (ν t) S (r2 (d := d)) := hm.total
  have hdelta : Mean (ν t) (if i = j then S else 0)
      (fun x => if i = j then r2 x else 0) := by
    by_cases hij : i = j
    · subst j
      simpa [S] using htrace
    · simp [hij]
      exact Mean.const _
  have hraw := hm.mean_raw i j
  have htensor : Mean (ν t) (((if i = j then S else 0)-rawMoment (ν t) i j)/order d)
      (fun x => tensor x i j) := by
    have hsub := hdelta.sub hraw
    simpa [tensor, S] using hsub.div (order d)
  have hc : Mean (ν t) (2*(if i = j then M t i else 0))
      (fun _ => 2*(if i = j then M t i else 0)) := Mean.const _
  have hmean := ((htensor.scale 2).add hc).sub (hraw.scale 4)
  have he : (fun x : Space d => backward (M t) (Conservation.pairMoment i j) x) =
      (fun x => 2*tensor x i j + 2*(if i = j then M t i else 0) - 4*(x i*x j)) :=
    funext fun x => backward_pairMoment hd (M t) i j x
  have hback := hmean.congr (fun x => (congrFun he x).symm)
  change ∫ x, backward (M t) (Conservation.pairMoment i j) x ∂ν t = _
  calc
    _ = (2*(((if i = j then S else 0)-rawMoment (ν t) i j)/order d) +
        2*(if i = j then M t i else 0)) - 4*rawMoment (ν t) i j := hback.value
    _ = 2*(if i = j then M t i else 0) +
        (2/order d)*((if i = j then ∑ k, diagonal (ν t) k else 0)-rawMoment (ν t) i j) -
          4*rawMoment (ν t) i j := by
      dsimp [S]
      have hq : order d ≠ 0 := ne_of_gt (order_pos hd)
      field_simp [hq]
      ring

theorem rhs_coordinate_continuous (h : LinearLaw M ν) (hd : 2 ≤ d)
    (hM : ∀ i t, 0 ≤ t → |M t i| ≤ 2) (i : Fin d) :
    ContinuousOn (rhs (ν := ν) (M := M) (Conservation.coordinateMoment i)) (Ioi (0:ℝ)) := by
  have hF := (moment_continuous (Conservation.coordinateMoment_spec i) h hd hM).mono
    Ioi_subset_Ici_self
  change ContinuousOn (fun t => firstMoment (ν t) i) (Ioi (0:ℝ)) at hF
  have hbase : ContinuousOn (fun t : ℝ => -2*firstMoment (ν t) i) (Ioi (0:ℝ)) :=
    continuousOn_const.mul hF
  apply hbase.congr
  intro t ht
  exact rhs_coordinate h hd i (le_of_lt ht)

theorem rhs_r2_continuous (h : LinearLaw M ν) (hd : 2 ≤ d)
    (hM : ∀ i t, 0 ≤ t → |M t i| ≤ 2)
    (hMc : ∀ i, Continuous (fun t => M t i)) :
    ContinuousOn (rhs (ν := ν) (M := M) (r2 (d := d))) (Ioi (0:ℝ)) := by
  have hE := (moment_continuous (Landau.Velocity.HighMoments.r2_polynomialMoment) h hd hM).mono
    Ioi_subset_Ici_self
  change ContinuousOn (fun t => ∫ x, r2 x ∂ν t) (Ioi (0:ℝ)) at hE
  have hMsum : ContinuousOn (fun t => ∑ i, M t i) (Ioi (0:ℝ)) := by
    apply continuousOn_finsetSum
    intro i hi
    exact (hMc i).continuousOn
  have hbase : ContinuousOn
      (fun t : ℝ => 2*(∑ i, M t i) - 2*(∫ x, r2 x ∂ν t)) (Ioi (0:ℝ)) := by
    exact (continuousOn_const.mul hMsum).sub (continuousOn_const.mul hE)
  apply hbase.congr
  intro t ht
  have htrace := (h.second t (le_of_lt ht)).total.value
  rw [rhs_r2 h hd (le_of_lt ht), ← htrace]

theorem diagonal_sum_continuous (h : LinearLaw M ν) (hd : 2 ≤ d)
    (hM : ∀ i t, 0 ≤ t → |M t i| ≤ 2) :
    ContinuousOn (fun t => ∑ i, diagonal (ν t) i) (Ioi (0:ℝ)) := by
  have hE := (moment_continuous (Landau.Velocity.HighMoments.r2_polynomialMoment) h hd hM).mono
    Ioi_subset_Ici_self
  change ContinuousOn (fun t => ∫ x, r2 x ∂ν t) (Ioi (0:ℝ)) at hE
  apply hE.congr
  intro t ht
  exact (h.second t (le_of_lt ht)).total.value.symm

theorem rhs_pairMoment_continuous (h : LinearLaw M ν) (hd : 2 ≤ d)
    (hM : ∀ i t, 0 ≤ t → |M t i| ≤ 2)
    (hMc : ∀ i, Continuous (fun t => M t i)) (i j : Fin d) :
    ContinuousOn (rhs (ν := ν) (M := M) (Conservation.pairMoment i j)) (Ioi (0:ℝ)) := by
  have hP := (moment_continuous (Conservation.pairMoment_spec i j) h hd hM).mono
    Ioi_subset_Ici_self
  change ContinuousOn (fun t => rawMoment (ν t) i j) (Ioi (0:ℝ)) at hP
  have hS := diagonal_sum_continuous h hd hM
  have hMi : ContinuousOn (fun t => M t i) (Ioi (0:ℝ)) := (hMc i).continuousOn
  have hI : ContinuousOn (fun t => if i = j then M t i else 0) (Ioi (0:ℝ)) := by
    by_cases hij : i = j
    · subst j
      simpa using hMi
    · simpa [hij] using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0:ℝ)) (Ioi (0:ℝ)))
  have hSI : ContinuousOn (fun t => if i = j then ∑ k, diagonal (ν t) k else 0)
      (Ioi (0:ℝ)) := by
    by_cases hij : i = j
    · simp [hij, hS]
    · simpa [hij] using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0:ℝ)) (Ioi (0:ℝ)))
  have hbaseOp : ContinuousOn
      (((fun _ : ℝ => (2:ℝ)) * (fun t => if i = j then M t i else 0)) +
        ((fun _ : ℝ => (2/order d)) *
          (fun t => (if i = j then ∑ k, diagonal (ν t) k else 0) - rawMoment (ν t) i j) -
          (fun _ : ℝ => (4:ℝ)) * (fun t => rawMoment (ν t) i j))) (Ioi (0:ℝ)) := by
    
    
    have hc2 : ContinuousOn (fun _ : ℝ => (2:ℝ)) (Ioi (0:ℝ)) := continuousOn_const
    have hcq : ContinuousOn (fun _ : ℝ => (2/order d)) (Ioi (0:ℝ)) := continuousOn_const
    have hc4 : ContinuousOn (fun _ : ℝ => (4:ℝ)) (Ioi (0:ℝ)) := continuousOn_const
    exact (hc2.mul hI).add ((hcq.mul (hSI.sub hP)).sub (hc4.mul hP))
  have hbase : ContinuousOn
      (fun t : ℝ => 2*(if i = j then M t i else 0) +
        (2/order d)*((if i = j then ∑ k, diagonal (ν t) k else 0)-rawMoment (ν t) i j) -
          4*rawMoment (ν t) i j) (Ioi (0:ℝ)) := by
    apply hbaseOp.congr
    intro t ht
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
    ring
  apply hbase.congr
  intro t ht
  exact rhs_pairMoment h hd (le_of_lt ht) i j

theorem prescribed_abs_le_two (h0 : Standard (ν 0)) (hd : 2 ≤ d)
    (i : Fin d) {t : ℝ} (ht : 0 ≤ t) :
    |prescribed (ν 0) t i| ≤ 2 := by
  have hD0 : 0 ≤ diffusivity (ν 0) i := h0.diffusivity_nonneg hd i
  have hq : 0 < order d := order_pos hd
  have hD2 : diffusivity (ν 0) i ≤ 2 := by
    unfold diffusivity
    apply (div_le_iff₀ hq).2
    have hdiag := h0.toSecondMoments.diag_nonneg i
    have hdq : (d:ℝ) ≤ 2 * order d := by
      unfold order
      have hdR : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
      nlinarith
    nlinarith
  have hθ0 : 0 ≤ thermalFactor d t := (thermalFactor_pos d t).le
  have hθ1 : thermalFactor d t ≤ 1 := thermalFactor_le hd ht
  have hform : prescribed (ν 0) t i =
      thermalFactor d t * diffusivity (ν 0) i + (1 - thermalFactor d t) := by
    unfold prescribed
    ring
  rw [hform, abs_le]
  constructor
  · have h1 : 0 ≤ thermalFactor d t * diffusivity (ν 0) i := mul_nonneg hθ0 hD0
    have h2 : 0 ≤ 1 - thermalFactor d t := by linarith
    linarith
  · have hmul : thermalFactor d t * diffusivity (ν 0) i ≤
      thermalFactor d t * 2 := mul_le_mul_of_nonneg_left hD2 hθ0
    nlinarith

theorem prescribed_continuous :
    ∀ i, Continuous (fun t => prescribed (ν 0) t i) :=
  fun i => prescribed_cont (ν 0) i

theorem coordinate_zero (h : LinearLaw (prescribed (ν 0)) ν)
    (h0 : Standard (ν 0)) (i : Fin d) {t : ℝ} (ht : 0 ≤ t) :
    firstMoment (ν t) i = 0 := by
  let M : ℝ → Fin d → ℝ := prescribed (ν 0)
  have hM : ∀ j s, 0 ≤ s → |M s j| ≤ 2 :=
    fun j s hs => prescribed_abs_le_two h0 h.dim j hs
  have hcont : ContinuousOn (fun s => firstMoment (ν s) i) (Ici (0:ℝ)) := by
    have hc := moment_continuous (Conservation.coordinateMoment_spec i) h h.dim hM
    change ContinuousOn (fun s => firstMoment (ν s) i) (Ici (0:ℝ)) at hc
    exact hc
  have hRcont : ContinuousOn (rhs (ν := ν) (M := M)
      (Conservation.coordinateMoment i)) (Ioi (0:ℝ)) :=
    rhs_coordinate_continuous h h.dim hM i
  have hode : ∀ s, 0 < s → HasDerivAt (fun u => firstMoment (ν u) i)
      (2 * (0 - firstMoment (ν s) i)) s := by
    intro s hs
    have hd' := moment_deriv (Conservation.coordinateMoment_spec i) h h.dim hM hRcont hs
    rw [rhs_coordinate h h.dim i hs.le] at hd'
    simpa [Conservation.coordinateMoment, firstMoment, pairing] using hd'
  have hsol := HighMoments.scalar_linear_ode_solution (A := 0) (rate := 2)
    hcont hode ht
  have hinit : firstMoment (ν 0) i = 0 := h0.centered i
  rw [hinit] at hsol
  simpa using hsol

theorem energy_eq_d (h : LinearLaw (prescribed (ν 0)) ν)
    (h0 : Standard (ν 0)) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, r2 x ∂ν t = (d:ℝ) := by
  let M : ℝ → Fin d → ℝ := prescribed (ν 0)
  let E : ℝ → ℝ := fun s => ∫ x, r2 x ∂ν s
  have hM : ∀ i s, 0 ≤ s → |M s i| ≤ 2 :=
    fun i s hs => prescribed_abs_le_two h0 h.dim i hs
  have hMc : ∀ i, Continuous (fun s => M s i) := prescribed_continuous
  have hcont : ContinuousOn E (Ici (0:ℝ)) := by
    have hc := moment_continuous Landau.Velocity.HighMoments.r2_polynomialMoment h h.dim hM
    change ContinuousOn E (Ici (0:ℝ))
    exact hc
  have hRcont : ContinuousOn (rhs (ν := ν) (M := M)
      (r2 (d := d))) (Ioi (0:ℝ)) := rhs_r2_continuous h h.dim hM hMc
  have hode : ∀ s, 0 < s → HasDerivAt E (2*((d:ℝ)-E s)) s := by
    intro s hs
    have hd' := moment_deriv Landau.Velocity.HighMoments.r2_polynomialMoment
      h h.dim hM hRcont hs
    have htrace : (∑ i, M s i) = (d:ℝ) :=
      (Standard.prescribed_allowed h0 h.dim hs.le).trace
    have hdiag : E s = (∑ i, diagonal (ν s) i) :=
      (h.second s hs.le).total.value
    rw [rhs_r2 h h.dim hs.le, htrace, ← hdiag] at hd'
    simpa [rhs, E, pairing, r2, mul_sub] using hd'
  have hsol := HighMoments.scalar_linear_ode_solution (A := (d:ℝ)) (rate := 2)
    hcont hode ht
  have hinit : E 0 = (d:ℝ) := h0.toSecondMoments.total.value.trans h0.trace
  rw [hinit] at hsol
  simpa [E] using hsol

theorem pair_offdiag_zero (h : LinearLaw (prescribed (ν 0)) ν)
    (h0 : Standard (ν 0)) (i j : Fin d) (hij : i ≠ j)
    {t : ℝ} (ht : 0 ≤ t) : rawMoment (ν t) i j = 0 := by
  let M : ℝ → Fin d → ℝ := prescribed (ν 0)
  let P : ℝ → ℝ := fun s => rawMoment (ν s) i j
  have hM : ∀ k s, 0 ≤ s → |M s k| ≤ 2 :=
    fun k s hs => prescribed_abs_le_two h0 h.dim k hs
  have hMc : ∀ k, Continuous (fun s => M s k) := prescribed_continuous
  have hcont : ContinuousOn P (Ici (0:ℝ)) := by
    have hc := moment_continuous (Conservation.pairMoment_spec i j) h h.dim hM
    change ContinuousOn P (Ici (0:ℝ))
    exact hc
  have hRcont : ContinuousOn (rhs (ν := ν) (M := M)
      (Conservation.pairMoment i j)) (Ioi (0:ℝ)) :=
    rhs_pairMoment_continuous h h.dim hM hMc i j
  have hode : ∀ s, 0 < s → HasDerivAt P ((4+2/order d)*(0-P s)) s := by
    intro s hs
    have hd' := moment_deriv (Conservation.pairMoment_spec i j) h h.dim hM hRcont hs
    rw [rhs_pairMoment h h.dim hs.le i j] at hd'
    simp [hij] at hd'
    change HasDerivAt P _ s at hd'
    convert hd' using 1
    simp [P]
    ring
  have hsol := HighMoments.scalar_linear_ode_solution (A := 0)
    (rate := 4+2/order d) hcont hode ht
  have hinit : P 0 = 0 := h0.diagonalized i j hij
  rw [hinit] at hsol
  simpa [P] using hsol

theorem pair_diag_matches (h : LinearLaw (prescribed (ν 0)) ν)
    (h0 : Standard (ν 0)) (i : Fin d) {t : ℝ} (ht : 0 ≤ t) :
    rawMoment (ν t) i i = (d:ℝ) - order d * prescribed (ν 0) t i := by
  let M : ℝ → Fin d → ℝ := prescribed (ν 0)
  let P : ℝ → ℝ := fun s => rawMoment (ν s) i i - ((d:ℝ)-order d*M s i)
  have hM : ∀ k s, 0 ≤ s → |M s k| ≤ 2 :=
    fun k s hs => prescribed_abs_le_two h0 h.dim k hs
  have hMc : ∀ k, Continuous (fun s => M s k) := prescribed_continuous
  have hPcont : ContinuousOn P (Ici (0:ℝ)) := by
    have hpair := (moment_continuous (Conservation.pairMoment_spec i i) h h.dim hM).mono
      (show Ioi (0:ℝ) ⊆ Ici 0 from Ioi_subset_Ici_self)
    have hmi : ContinuousOn (fun s => M s i) (Ioi (0:ℝ)) := (hMc i).continuousOn
    have hbase : ContinuousOn (fun s => rawMoment (ν s) i i -
        ((d:ℝ)-order d*M s i)) (Ioi (0:ℝ)) := by
      have hraw : ContinuousOn (fun s => rawMoment (ν s) i i) (Ioi (0:ℝ)) := by
        change ContinuousOn (fun s => pairing (ν s) (Conservation.pairMoment i i)) (Ioi 0)
        exact hpair
      exact hraw.sub (continuousOn_const.sub (continuousOn_const.mul hmi))
    have hpair0 := moment_continuous (Conservation.pairMoment_spec i i) h h.dim hM
    have hmi0 : ContinuousOn (fun s => M s i) (Ici (0:ℝ)) := hMc i |>.continuousOn
    change ContinuousOn P (Ici (0:ℝ))
    exact hpair0.sub (continuousOn_const.sub (continuousOn_const.mul hmi0))
  have hpairR : ContinuousOn (rhs (ν := ν) (M := M)
      (Conservation.pairMoment i i)) (Ioi (0:ℝ)) :=
    rhs_pairMoment_continuous h h.dim hM hMc i i
  have hMderiv (s : ℝ) (hs : 0 < s) :
      HasDerivAt (fun u => M u i) (driftRate (M s) (order d) i) s :=
    prescribed_derivative (ν 0) i s
  have hPderiv : ∀ s, 0 < s → HasDerivAt P
      (-(4+2/order d)*P s) s := by
    intro s hs
    have hraw' := moment_deriv (Conservation.pairMoment_spec i i)
      h h.dim hM hpairR hs
    have hE := energy_eq_d h h0 hs.le
    have hM' := hMderiv s hs
    have hcoeff : driftRate (M s) (order d) i =
        -(4*(d:ℝ)/order d)*(M s i - 1) := by
      unfold driftRate
      ring
    have hS' : HasDerivAt (fun u => (d:ℝ)-order d*M u i)
        (4*(d:ℝ)*(M s i-1)) s := by
      have hh := (hM'.const_mul (-(order d))).const_add (d:ℝ)
      convert hh using 1
      · funext u
        ring
      · rw [hcoeff]
        have hq : order d ≠ 0 := ne_of_gt (order_pos h.dim)
        field_simp [hq]
        
    have hsub := hraw'.sub hS'
    apply HasDerivAt.congr_deriv hsub
    have htrace : (∑ k, diagonal (ν s) k) = (d:ℝ) := by
      calc
        _ = ∫ x, r2 x ∂ν s := (h.second s hs.le).total.value.symm
        _ = (d:ℝ) := hE
    rw [rhs_pairMoment h h.dim hs.le i i]
    simp only [ite_true]
    rw [htrace]
    dsimp [M, P]
    unfold order
    have hq : (d:ℝ)-1 ≠ 0 := by
      have := order_pos h.dim
      unfold order at this
      linarith
    field_simp [hq]
    ring
  have hsol := HighMoments.scalar_linear_ode_solution (A := 0)
    (rate := 4+2/order d) hPcont (by
      intro s hs
      convert hPderiv s hs using 1
      ring) ht
  have hP0 : P 0 = 0 := by
    have hq : order d ≠ 0 := ne_of_gt (order_pos h.dim)
    dsimp [P, M]
    rw [prescribed_zero]
    unfold diffusivity
    unfold diagonal
    field_simp [hq]
    ring
  rw [hP0] at hsol
  have hres := hsol
  dsimp [P, M] at hres
  linarith

theorem diffusivity_eq_prescribed (h : LinearLaw (prescribed (ν 0)) ν)
    (h0 : Standard (ν 0)) {t : ℝ} (ht : 0 ≤ t) :
    diffusivity (ν t) = prescribed (ν 0) t := by
  funext i
  have hp := pair_diag_matches h h0 i ht
  unfold diffusivity
  unfold diagonal
  change ((d:ℝ)-rawMoment (ν t) i i)/order d = prescribed (ν 0) t i
  rw [hp]
  have hq : order d ≠ 0 := ne_of_gt (order_pos h.dim)
  field_simp [hq]
  ring

theorem momentFlow (h : LinearLaw (prescribed (ν 0)) ν) (h0 : Standard (ν 0)) :
    MomentFlow ν := by
  have hs : ∀ t, 0 ≤ t → Standard (ν t) := by
    intro t ht
    refine ⟨h.second t ht, h.prob t ht, ?_, ?_, ?_⟩
    · intro i
      exact coordinate_zero h h0 i ht
    · intro i j hij
      exact pair_offdiag_zero h h0 i j hij ht
    · calc
        ∑ i, diagonal (ν t) i = ∫ x, r2 x ∂ν t := (h.second t ht).total.value.symm
        _ = (d:ℝ) := energy_eq_d h h0 ht
  exact h.self_consistent hs (fun t ht => diffusivity_eq_prescribed h h0 ht)


end
end Landau.Velocity.LinearMoments
