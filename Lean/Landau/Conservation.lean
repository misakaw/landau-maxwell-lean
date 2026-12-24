module

public import Landau.Weak
public import Landau.TimeZero
public import Landau.Cutoff
public import Landau.RawCollision

@[expose] public section

namespace Landau.Velocity.Conservation

open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {d : ℕ} {μ : Curve d}

/-- The weak hypotheses control the full mass on every bounded time interval. -/
theorem mass_bounded (h : Weak μ) {b : ℝ} (hb : 0 ≤ b) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 b, mass (μ t) ≤ C := by
  obtain ⟨C₂, hC₂⟩ := h.bounded b hb
  let F : ℝ → ℝ := fun t => pairing (μ t) (cut (d := d) 0)
  have hFcont : ContinuousOn F (Ici (0 : ℝ)) := by
    apply h.cont
    · fun_prop
    · exact cut_compact 0
  have hpair_bdd : BddAbove (F '' Icc (0 : ℝ) b) :=
    isCompact_Icc.bddAbove_image (hFcont.mono fun _ ht => ht.1)
  obtain ⟨Cp, hCp⟩ := hpair_bdd
  refine ⟨Cp + C₂, ?_⟩
  intro t ht
  have ht0 : 0 ≤ t := ht.1
  have hfinite := h.finite t ht0
  have hsecond := h.second t ht0
  have hcutInt : Integrable (cut (d := d) 0) (μ t) := by
    exact (smooth_cut (d := d) 0).continuous.integrable_of_hasCompactSupport
      (cut_compact 0)
  have hr2Int : Integrable (r2 (d := d)) (μ t) := hsecond.total.integrable
  have hpoint : ∀ v : Space d, (1 : ℝ) ≤ cut 0 v + r2 v := by
    intro v
    have hr2 := r2_nonneg v
    by_cases hv : r2 v ≤ 1
    · have hcut : cut 0 v = 1 := by
        unfold cut scale
        apply bump.one_of_mem_closedBall
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        norm_num [bump, abs_of_nonneg hr2]
        exact hv
      rw [hcut]
      linarith
    · have hcut : 0 ≤ bump (scale 0 * r2 v) :=
        bump.nonneg' (scale 0 * r2 v)
      change 1 ≤ bump (scale 0 * r2 v) + r2 v
      linarith [lt_of_not_ge hv]
  have hmassInt : (∫ _ : Space d, (1 : ℝ) ∂μ t) = mass (μ t) := by
    simp [mass]
  have hmassle : mass (μ t) ≤ F t + ∫ v, r2 v ∂μ t := by
    rw [← hmassInt, show F t = ∫ v, cut 0 v ∂μ t by rfl]
    calc
      (∫ v, (1 : ℝ) ∂μ t) ≤ ∫ v, (cut 0 v + r2 v) ∂μ t := by
        apply integral_mono
        · exact integrable_const 1
        · exact hcutInt.add hr2Int
        · exact hpoint
      _ = (∫ v, cut 0 v ∂μ t) + ∫ v, r2 v ∂μ t := integral_add hcutInt hr2Int
  have hpairle : F t ≤ Cp := by
    apply hCp
    exact Set.mem_image_of_mem F ht
  have hsecondle := hC₂ t ht
  linarith

lemma bump_first_second_bounds :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ x : ℝ, |deriv (bump : ℝ → ℝ) x| ≤ C₁) ∧
      (∀ x : ℝ, |deriv (deriv (bump : ℝ → ℝ)) x| ≤ C₂) := by
  have hb₁ : ContDiff ℝ ∞ (deriv (bump : ℝ → ℝ)) :=
    smooth_bump.iterate_deriv 1
  have hb₂ : ContDiff ℝ ∞ (deriv (deriv (bump : ℝ → ℝ))) :=
    smooth_bump.iterate_deriv 2
  obtain ⟨C₁, hC₁⟩ := bump.hasCompactSupport.deriv.exists_bound_of_continuous
    hb₁.continuous
  obtain ⟨C₂, hC₂⟩ := bump.hasCompactSupport.deriv.deriv.exists_bound_of_continuous
    hb₂.continuous
  have hC₁' : 0 ≤ C₁ := (abs_nonneg _).trans (by simpa [Real.norm_eq_abs] using hC₁ 0)
  have hC₂' : 0 ≤ C₂ := (abs_nonneg _).trans (by simpa [Real.norm_eq_abs] using hC₂ 0)
  refine ⟨C₁, C₂, hC₁', hC₂', ?_, ?_⟩
  · intro x
    simpa [Real.norm_eq_abs] using hC₁ x
  · intro x
    simpa [Real.norm_eq_abs] using hC₂ x

lemma D2_cut_formula (i j : Fin d) (n : ℕ) (x : Space d) :
    D i (D j (cut n)) x =
      deriv (deriv (bump : ℝ → ℝ)) (scale n * r2 x) *
          (scale n * (2 * x i)) * (scale n * (2 * x j)) +
        deriv (bump : ℝ → ℝ) (scale n * r2 x) *
          (scale n * (2 * (if i = j then 1 else 0 : ℝ))) := by
  let u : Space d → ℝ := fun y => scale n * r2 y
  let f : Space d → ℝ := fun y => deriv (bump : ℝ → ℝ) (u y)
  let g : Space d → ℝ := fun y => scale n * (2 * y j)
  have hu : ContDiff ℝ ∞ u := contDiff_const.mul smooth_r2
  have hf : ContDiff ℝ ∞ f := (smooth_bump.iterate_deriv 1).comp hu
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul
    (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin d => ℝ) j))
  have hdu : D i u x = scale n * (2 * x i) := by
    dsimp [u]
    rw [D_mul i x contDiff_const smooth_r2, D_const, zero_mul,
      D_r2]
    ring
  have hdf : D i f x = deriv (deriv (bump : ℝ → ℝ)) (u x) *
      (scale n * (2 * x i)) := by
    have hc := ((smooth_bump.iterate_deriv 1).differentiable (by simp) (u x)).hasDerivAt
      |>.comp_hasFDerivAt x (hu.differentiable (by simp) x).hasFDerivAt |>.fderiv
    have hc' : fderiv ℝ ((deriv (bump : ℝ → ℝ)) ∘ u) x =
        deriv (deriv (bump : ℝ → ℝ)) (u x) • fderiv ℝ u x := by
      simpa using hc
    dsimp [D]
    change fderiv ℝ ((deriv (bump : ℝ → ℝ)) ∘ u) x (e i) = _
    rw [hc']
    change deriv (deriv (bump : ℝ → ℝ)) (u x) * D i u x = _
    rw [hdu]
  have hdg : D i g x = scale n * (2 * (if i = j then 1 else 0 : ℝ)) := by
    dsimp [g]
    rw [D_mul i x contDiff_const
      (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin d => ℝ) j)),
      D_const, zero_mul]
    rw [D_mul i x contDiff_const
      (contDiff_apply ℝ (fun _ : Fin d => ℝ) j), D_const, zero_mul, D_coord]
    ring
  have hfun : (fun y => D j (cut n) y) = fun y => f y * g y := by
    funext y
    rw [D_cut]
  change D i (fun y => D j (cut n) y) x = _
  rw [hfun, D_mul i x hf hg, hdf, hdg]

lemma cut_support_radius_first {y : ℝ}
    (hy : deriv (bump : ℝ → ℝ) y ≠ 0) : y ≤ 2 := by
  have hts : y ∈ tsupport (deriv (bump : ℝ → ℝ)) :=
    subset_tsupport _ (Function.mem_support.mpr hy)
  have hts' : y ∈ tsupport (bump : ℝ → ℝ) := tsupport_deriv_subset hts
  rw [bump.tsupport_eq, Metric.mem_closedBall, dist_zero_right,
    Real.norm_eq_abs] at hts'
  exact le_trans (le_abs_self y) hts'

lemma cut_support_radius_second {y : ℝ}
    (hy : deriv (deriv (bump : ℝ → ℝ)) y ≠ 0) : y ≤ 2 := by
  have hts : y ∈ tsupport (deriv (deriv (bump : ℝ → ℝ))) :=
    subset_tsupport _ (Function.mem_support.mpr hy)
  have hts' : y ∈ tsupport (deriv (bump : ℝ → ℝ)) := tsupport_deriv_subset hts
  have hts'' : y ∈ tsupport (bump : ℝ → ℝ) := tsupport_deriv_subset hts'
  rw [bump.tsupport_eq, Metric.mem_closedBall, dist_zero_right,
    Real.norm_eq_abs] at hts''
  exact le_trans (le_abs_self y) hts''

lemma coordinate_sq_le_r2 (x : Space d) (i : Fin d) :
    (x i) ^ 2 ≤ r2 x :=
  Finset.single_le_sum (f := fun j => (x j) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

lemma coordinate_abs_le_sqrt_r2 (x : Space d) (i : Fin d) :
    |x i| ≤ Real.sqrt (r2 x) := by
  have hs := coordinate_sq_le_r2 x i
  have hsqrt := Real.sq_sqrt (r2_nonneg x)
  have habs : |x i| ^ 2 = (x i) ^ 2 := sq_abs _
  nlinarith [Real.sqrt_nonneg (r2 x)]

lemma coordinate_abs_prod_le_r2 (x : Space d) (i j : Fin d) :
    |x i| * |x j| ≤ r2 x := by
  have hi := coordinate_sq_le_r2 x i
  have hj := coordinate_sq_le_r2 x j
  have hab : 2 * |x i| * |x j| ≤ (x i) ^ 2 + (x j) ^ 2 := by
    nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
  nlinarith

lemma cut_gradient_weighted (C₁ : ℝ) (hC₁ : 0 ≤ C₁)
    (hb₁ : ∀ y : ℝ, |deriv (bump : ℝ → ℝ) y| ≤ C₁)
    (n : ℕ) (x : Space d) (i : Fin d) :
    (1 + r2 x) * |D i (cut n) x| ≤
      6 * C₁ * (1 + Real.sqrt (r2 x)) := by
  let s := scale n * r2 x
  have hscale0 : 0 ≤ scale n := (scale_pos n).le
  have hscale1 : scale n ≤ 1 := scale_le n
  have hR : 0 ≤ r2 x := r2_nonneg x
  have hroot : 0 ≤ Real.sqrt (r2 x) := Real.sqrt_nonneg _
  have hxi : |x i| ≤ Real.sqrt (r2 x) := coordinate_abs_le_sqrt_r2 x i
  have hs0 : 0 ≤ s := mul_nonneg hscale0 hR
  have hD : D i (cut n) x = deriv (bump : ℝ → ℝ) s *
      (scale n * (2 * x i)) := by simpa [s] using D_cut i n x
  by_cases hb : deriv (bump : ℝ → ℝ) s = 0
  · simp only [hD, hb, abs_zero, zero_mul]
    nlinarith [hC₁, hroot]
  · have hs2 : s ≤ 2 := cut_support_radius_first hb
    have hlin : scale n * r2 x ≤ 2 := by simpa [s] using hs2
    have hscaleXi : scale n * |x i| ≤ Real.sqrt (r2 x) := by
      simpa using mul_le_mul hscale1 hxi (abs_nonneg _) (by norm_num)
    have hlinXi : (scale n * r2 x) * |x i| ≤
        2 * Real.sqrt (r2 x) := by
      exact (mul_le_mul_of_nonneg_right hlin (abs_nonneg _)).trans
        (by nlinarith [hxi])
    have hA : (1 + r2 x) * scale n * |x i| ≤
        3 * Real.sqrt (r2 x) := by
      calc
        (1 + r2 x) * scale n * |x i| =
            scale n * |x i| + (scale n * r2 x) * |x i| := by ring
        _ ≤ Real.sqrt (r2 x) + 2 * Real.sqrt (r2 x) :=
          add_le_add hscaleXi hlinXi
        _ = 3 * Real.sqrt (r2 x) := by ring
    rw [hD, abs_mul, abs_mul, abs_of_pos (scale_pos n),
      abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
    calc
      (1 + r2 x) *
          (|deriv (bump : ℝ → ℝ) s| * (scale n * (2 * |x i|))) =
          (2 * |deriv (bump : ℝ → ℝ) s|) *
            ((1 + r2 x) * scale n * |x i|) := by ring
      _ ≤ (2 * C₁) * (3 * Real.sqrt (r2 x)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hb₁ s) (by norm_num)) hA
          (by positivity) (by positivity)
      _ ≤ 6 * C₁ * (1 + Real.sqrt (r2 x)) := by nlinarith [hC₁, hroot]

lemma cut_hessian_weighted (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hb₁ : ∀ y : ℝ, |deriv (bump : ℝ → ℝ) y| ≤ C₁)
    (hb₂ : ∀ y : ℝ, |deriv (deriv (bump : ℝ → ℝ)) y| ≤ C₂)
    (n : ℕ) (x : Space d) (i j : Fin d) :
    (1 + r2 x) * |D i (D j (cut n)) x| ≤ 24 * C₂ + 6 * C₁ := by
  let R := r2 x
  let s := scale n * R
  have hscale0 : 0 ≤ scale n := (scale_pos n).le
  have hscale1 : scale n ≤ 1 := scale_le n
  have hR : 0 ≤ R := r2_nonneg x
  have hs0 : 0 ≤ s := mul_nonneg hscale0 hR
  have hdelta : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by
    by_cases hij : i = j <;> simp [hij]
  have hD := D2_cut_formula i j n x
  rw [hD]
  have hfirst :
      (1 + R) *
          |deriv (deriv (bump : ℝ → ℝ)) (scale n * R) *
            (scale n * (2 * x i)) * (scale n * (2 * x j))| ≤ 24 * C₂ := by
    by_cases hz : deriv (deriv (bump : ℝ → ℝ)) (scale n * R) = 0
    · simp only [hz, abs_zero, zero_mul]
      nlinarith [hC₂]
    · have hs2 : s ≤ 2 := by simpa [s] using cut_support_radius_second hz
      have hfirst₁ : scale n * (scale n * R) ≤ 2 := by
        calc
          scale n * (scale n * R) ≤ 1 * (scale n * R) :=
            mul_le_mul_of_nonneg_right hscale1 hs0
          _ ≤ 2 := by nlinarith [hs2]
      have hfirst₂ : (scale n * R) ^ 2 ≤ 4 := by nlinarith [hs0, hs2]
      have hA : (1 + R) * scale n * scale n * R ≤ 6 := by
        have hid : (1 + R) * scale n * scale n * R =
            scale n * (scale n * R) + (scale n * R) ^ 2 := by ring
        rw [hid]
        linarith
      simp only [abs_mul, abs_of_pos (scale_pos n),
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hcoord := coordinate_abs_prod_le_r2 x i j
      calc
        (1 + R) *
            (|deriv (deriv (bump : ℝ → ℝ)) (scale n * R)| *
              (scale n * (2 * |x i|)) * (scale n * (2 * |x j|))) =
            (4 * |deriv (deriv (bump : ℝ → ℝ)) (scale n * R)|) *
              ((1 + R) * scale n * scale n * (|x i| * |x j|)) := by ring
        _ ≤ (4 * |deriv (deriv (bump : ℝ → ℝ)) (scale n * R)|) *
              ((1 + R) * scale n * scale n * R) := by
          calc
            (4 * |deriv (deriv (bump : ℝ → ℝ)) (scale n * R)|) *
                ((1 + R) * scale n * scale n * (|x i| * |x j|)) =
                ((4 * |deriv (deriv (bump : ℝ → ℝ)) (scale n * R)|) *
                  ((1 + R) * scale n * scale n)) * (|x i| * |x j|) := by ring
            _ ≤ ((4 * |deriv (deriv (bump : ℝ → ℝ)) (scale n * R)|) *
                  ((1 + R) * scale n * scale n)) * R :=
                mul_le_mul_of_nonneg_left hcoord (by positivity)
            _ = (4 * |deriv (deriv (bump : ℝ → ℝ)) (scale n * R)|) *
                  ((1 + R) * scale n * scale n * R) := by ring
        _ ≤ (4 * C₂) * 6 := by
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (hb₂ (scale n * R)) (by norm_num)) hA
            (by positivity) (by positivity)
        _ = 24 * C₂ := by ring
  have hsecond :
      (1 + R) *
        |deriv (bump : ℝ → ℝ) (scale n * R) *
          (scale n * (2 * (if i = j then 1 else 0 : ℝ)))| ≤ 6 * C₁ := by
    by_cases hz : deriv (bump : ℝ → ℝ) (scale n * R) = 0
    · simp only [hz, abs_zero, zero_mul]
      nlinarith [hC₁]
    · have hs2 : scale n * R ≤ 2 := by
        simpa [s] using cut_support_radius_first hz
      have hB : (1 + R) * scale n ≤ 3 := by
        calc
          (1 + R) * scale n = scale n + scale n * R := by ring
          _ ≤ 1 + 2 := add_le_add hscale1 hs2
          _ = 3 := by norm_num
      simp only [abs_mul, abs_of_pos (scale_pos n),
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc
        (1 + R) *
            (|deriv (bump : ℝ → ℝ) (scale n * R)| *
              (scale n * (2 * |(if i = j then (1 : ℝ) else 0)|))) =
            (2 * |deriv (bump : ℝ → ℝ) (scale n * R)|) *
              ((1 + R) * scale n * |(if i = j then (1 : ℝ) else 0)|) := by ring
        _ ≤ (2 * C₁) * 3 := by
          have hbd : (1 + R) * scale n * |(if i = j then (1 : ℝ) else 0)| ≤ 3 := by
            calc
              (1 + R) * scale n * |(if i = j then (1 : ℝ) else 0)| ≤
                  3 * |(if i = j then (1 : ℝ) else 0)| :=
                mul_le_mul_of_nonneg_right hB (abs_nonneg _)
              _ ≤ 3 * 1 := mul_le_mul_of_nonneg_left hdelta (by norm_num)
              _ = 3 := by ring
          calc
            (2 * |deriv (bump : ℝ → ℝ) (scale n * R)|) *
                ((1 + R) * scale n * |(if i = j then (1 : ℝ) else 0)|) ≤
                (2 * C₁) * ((1 + R) * scale n * |(if i = j then (1 : ℝ) else 0)|) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hb₁ (scale n * R)) (by norm_num))
                (by positivity)
            _ ≤ (2 * C₁) * 3 := mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = 6 * C₁ := by ring
  calc
    (1 + R) * |deriv (deriv (bump : ℝ → ℝ)) (scale n * R) *
        (scale n * (2 * x i)) * (scale n * (2 * x j)) +
        deriv (bump : ℝ → ℝ) (scale n * R) *
          (scale n * (2 * (if i = j then 1 else 0 : ℝ)))| ≤
      (1 + R) *
        (|deriv (deriv (bump : ℝ → ℝ)) (scale n * R) *
          (scale n * (2 * x i)) * (scale n * (2 * x j))| +
         |deriv (bump : ℝ → ℝ) (scale n * R) *
          (scale n * (2 * (if i = j then 1 else 0 : ℝ)))|) := by
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    _ = (1 + R) * |deriv (deriv (bump : ℝ → ℝ)) (scale n * R) *
          (scale n * (2 * x i)) * (scale n * (2 * x j))| +
        (1 + R) * |deriv (bump : ℝ → ℝ) (scale n * R) *
          (scale n * (2 * (if i = j then 1 else 0 : ℝ)))| := by ring
    _ ≤ 24 * C₂ + 6 * C₁ := add_le_add hfirst hsecond

def oneMoment : Space d → ℝ := fun _ => 1
def coordinateMoment (i : Fin d) : Space d → ℝ := fun x => x i
def pairMoment (i j : Fin d) : Space d → ℝ := fun x => x i * x j

structure PolynomialMoment (p : Space d → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ p
  value_bound : ∀ x, |p x| ≤ 1 + r2 x
  gradient_bound : ∀ i x, |D i p x| ≤ 2 * (1 + Real.sqrt (r2 x))
  hessian_bound : ∀ i j x, |D i (D j p) x| ≤ 2

lemma oneMoment_spec : PolynomialMoment (oneMoment (d := d)) := by
  refine ⟨contDiff_const, ?_, ?_, ?_⟩
  · intro x
    change |(1 : ℝ)| ≤ 1 + r2 x
    simpa using add_le_add_left (r2_nonneg x) 1
  · intro i x
    change |D i (fun _ : Space d => (1 : ℝ)) x| ≤ _
    rw [D_const]
    rw [abs_zero]
    positivity
  · intro i j x
    change |D i (D j (fun _ : Space d => (1 : ℝ))) x| ≤ 2
    have hfun : D j (fun _ : Space d => (1 : ℝ)) = fun _ => 0 := by
      funext y
      exact D_const j y 1
    rw [hfun, D_const]
    norm_num

lemma coordinateMoment_spec (i : Fin d) :
    PolynomialMoment (coordinateMoment i) := by
  refine ⟨contDiff_apply ℝ (fun _ : Fin d => ℝ) i, ?_, ?_, ?_⟩
  · intro x
    change |x i| ≤ 1 + r2 x
    exact coord_bound i x
  · intro j x
    change |D j (fun y : Space d => y i) x| ≤ _
    rw [D_coord]
    by_cases h : j = i <;> simp [h] <;> nlinarith [Real.sqrt_nonneg (r2 x)]
  · intro j k x
    change |D j (D k (fun y : Space d => y i)) x| ≤ 2
    have hfun : D k (fun y : Space d => y i) =
        fun _ => (if k = i then 1 else 0 : ℝ) := by
      funext y
      exact D_coord k i y
    rw [hfun, D_const]
    norm_num

lemma D_pairMoment (i j k : Fin d) (x : Space d) :
    D k (pairMoment i j) x =
      (if k = i then 1 else 0 : ℝ) * x j +
        x i * (if k = j then 1 else 0 : ℝ) := by
  change D k (fun y : Space d => y i * y j) x = _
  rw [D_mul k x
    (contDiff_apply ℝ (fun _ : Fin d => ℝ) i)
    (contDiff_apply ℝ (fun _ : Fin d => ℝ) j), D_coord, D_coord]

lemma D2_pairMoment (i j k l : Fin d) (x : Space d) :
    D k (D l (pairMoment i j)) x =
      (if l = i then 1 else 0 : ℝ) * (if k = j then 1 else 0 : ℝ) +
        (if k = i then 1 else 0 : ℝ) * (if l = j then 1 else 0 : ℝ) := by
  have hf : D l (pairMoment i j) = fun y =>
      (if l = i then 1 else 0 : ℝ) * y j +
        y i * (if l = j then 1 else 0 : ℝ) := by
    funext y
    exact D_pairMoment i j l y
  rw [hf]
  simp (disch := fun_prop) only [D_add, D_mul, D_const, D_coord]
  ring

lemma pairMoment_spec (i j : Fin d) : PolynomialMoment (pairMoment i j) := by
  refine ⟨(contDiff_apply ℝ (fun _ : Fin d => ℝ) i).mul
      (contDiff_apply ℝ (fun _ : Fin d => ℝ) j), ?_, ?_, ?_⟩
  · intro x
    change |x i * x j| ≤ 1 + r2 x
    rw [abs_mul]
    exact (coordinate_abs_prod_le_r2 x i j).trans (by linarith [r2_nonneg x])
  · intro k x
    rw [D_pairMoment]
    have hi := coordinate_abs_le_sqrt_r2 x j
    have hj := coordinate_abs_le_sqrt_r2 x i
    have hδi : |(if k = i then (1 : ℝ) else 0)| ≤ 1 := by
      by_cases h : k = i <;> simp [h]
    have hδj : |(if k = j then (1 : ℝ) else 0)| ≤ 1 := by
      by_cases h : k = j <;> simp [h]
    calc
      |(if k = i then (1 : ℝ) else 0) * x j +
          x i * (if k = j then (1 : ℝ) else 0)| ≤
          |(if k = i then (1 : ℝ) else 0) * x j| +
          |x i * (if k = j then (1 : ℝ) else 0)| := abs_add_le _ _
      _ ≤ Real.sqrt (r2 x) + Real.sqrt (r2 x) := by
        rw [abs_mul, abs_mul]
        have hleft : |(if k = i then (1 : ℝ) else 0)| * |x j| ≤ Real.sqrt (r2 x) := by
          calc
            |(if k = i then (1 : ℝ) else 0)| * |x j| ≤ 1 * |x j| :=
              mul_le_mul_of_nonneg_right hδi (abs_nonneg _)
            _ ≤ Real.sqrt (r2 x) := by simpa using hi
        have hright : |x i| * |(if k = j then (1 : ℝ) else 0)| ≤ Real.sqrt (r2 x) := by
          calc
            |x i| * |(if k = j then (1 : ℝ) else 0)| ≤ |x i| * 1 :=
              mul_le_mul_of_nonneg_left hδj (abs_nonneg _)
            _ ≤ Real.sqrt (r2 x) := by simpa using hj
        exact add_le_add hleft hright
      _ ≤ 2 * (1 + Real.sqrt (r2 x)) := by nlinarith [Real.sqrt_nonneg (r2 x)]
  · intro k l x
    rw [D2_pairMoment]
    have h₁ : |(if l = i then (1 : ℝ) else 0) * (if k = j then 1 else 0)| ≤ 1 := by
      by_cases hli : l = i <;> by_cases hkj : k = j <;> simp [hli, hkj]
    have h₂ : |(if k = i then (1 : ℝ) else 0) * (if l = j then 1 else 0)| ≤ 1 := by
      by_cases hki : k = i <;> by_cases hlj : l = j <;> simp [hki, hlj]
    calc
      |(if l = i then (1 : ℝ) else 0) * (if k = j then 1 else 0) +
          (if k = i then (1 : ℝ) else 0) * (if l = j then 1 else 0)| ≤
          |(if l = i then (1 : ℝ) else 0) * (if k = j then 1 else 0)| +
          |(if k = i then (1 : ℝ) else 0) * (if l = j then 1 else 0)| := abs_add_le _ _
      _ ≤ 2 := by linarith [h₁, h₂]

def cutMoment (p : Space d → ℝ) (n : ℕ) : Space d → ℝ :=
  fun x => p x * cut n x

lemma smooth_cutMoment {p : Space d → ℝ} (hp : PolynomialMoment p) (n : ℕ) :
    ContDiff ℝ ∞ (cutMoment p n) := hp.smooth.mul (smooth_cut n)

lemma compact_cutMoment (p : Space d → ℝ) (n : ℕ) :
    HasCompactSupport (cutMoment p n) := (cut_compact n).mul_left

lemma D_cutMoment {p : Space d → ℝ} (hp : PolynomialMoment p)
    (n : ℕ) (i : Fin d) (x : Space d) :
    D i (cutMoment p n) x = D i p x * cut n x + p x * D i (cut n) x := by
  change D i (fun y => p y * cut n y) x = _
  exact D_mul i x hp.smooth (smooth_cut n)

lemma D2_cutMoment {p : Space d → ℝ} (hp : PolynomialMoment p)
    (n : ℕ) (i j : Fin d) (x : Space d) :
    D i (D j (cutMoment p n)) x =
      D i (D j p) x * cut n x + D j p x * D i (cut n) x +
        D i p x * D j (cut n) x + p x * D i (D j (cut n)) x := by
  have hfun : D j (cutMoment p n) =
      fun y => D j p y * cut n y + p y * D j (cut n) y := by
    funext y
    exact D_cutMoment hp n j y
  rw [hfun]
  have h₁ : ContDiff ℝ ∞ (fun y => D j p y * cut n y) :=
    (smooth_D j hp.smooth).mul (smooth_cut n)
  have h₂ : ContDiff ℝ ∞ (fun y => p y * D j (cut n) y) :=
    hp.smooth.mul (smooth_D j (smooth_cut n))
  rw [D_add i x h₁ h₂, D_mul i x (smooth_D j hp.smooth) (smooth_cut n),
    D_mul i x hp.smooth (smooth_D j (smooth_cut n))]
  ring

lemma D2_cut_limit (i j : Fin d) (x : Space d) :
    Tendsto (fun n => D i (D j (cut n)) x) atTop (𝓝 0) := by
  have hfun : (fun n => D i (D j (cut n)) x) = fun n =>
      deriv (deriv (bump : ℝ → ℝ)) (scale n * r2 x) *
          (scale n * (2 * x i)) * (scale n * (2 * x j)) +
        deriv (bump : ℝ → ℝ) (scale n * r2 x) *
          (scale n * (2 * (if i = j then 1 else 0 : ℝ))) := by
    funext n
    exact D2_cut_formula i j n x
  rw [hfun]
  have hu : Tendsto (fun n => scale n * r2 x) atTop (𝓝 0) := by
    simpa using scale_tendsto.mul_const (r2 x)
  have hb₂ : Tendsto
      (fun n => deriv (deriv (bump : ℝ → ℝ)) (scale n * r2 x)) atTop
      (𝓝 (deriv (deriv (bump : ℝ → ℝ)) 0)) :=
    ((smooth_bump.iterate_deriv 2).continuous.tendsto 0).comp hu
  have hb₁ : Tendsto
      (fun n => deriv (bump : ℝ → ℝ) (scale n * r2 x)) atTop
      (𝓝 (deriv (bump : ℝ → ℝ) 0)) :=
    ((smooth_bump.iterate_deriv 1).continuous.tendsto 0).comp hu
  have hxi : Tendsto (fun n => scale n * (2 * x i)) atTop (𝓝 0) :=
    by simpa using scale_tendsto.mul_const (2 * x i)
  have hxj : Tendsto (fun n => scale n * (2 * x j)) atTop (𝓝 0) :=
    by simpa using scale_tendsto.mul_const (2 * x j)
  have hδ : Tendsto (fun n => scale n * (2 * (if i = j then 1 else 0 : ℝ)))
      atTop (𝓝 0) := by
    simpa using scale_tendsto.mul_const (2 * (if i = j then 1 else 0 : ℝ))
  have hfirst : Tendsto
      (fun n => deriv (deriv (bump : ℝ → ℝ)) (scale n * r2 x) *
          (scale n * (2 * x i)) * (scale n * (2 * x j))) atTop (𝓝 0) := by
    simpa using (hb₂.mul hxi).mul hxj
  have hsecond : Tendsto
      (fun n => deriv (bump : ℝ → ℝ) (scale n * r2 x) *
          (scale n * (2 * (if i = j then 1 else 0 : ℝ)))) atTop (𝓝 0) := by
    simpa using hb₁.mul hδ
  simpa using hfirst.add hsecond

lemma cutMoment_limit {p : Space d → ℝ} (_hp : PolynomialMoment p) (x : Space d) :
    Tendsto (fun n => cutMoment p n x) atTop (𝓝 (p x)) := by
  simpa [cutMoment, mul_comm] using (cut_limit x).mul_const (p x)

lemma D_cutMoment_limit {p : Space d → ℝ} (hp : PolynomialMoment p)
    (i : Fin d) (x : Space d) :
    Tendsto (fun n => D i (cutMoment p n) x) atTop (𝓝 (D i p x)) := by
  have hfun : (fun n => D i (cutMoment p n) x) =
      fun n => D i p x * cut n x + p x * D i (cut n) x := by
    funext n
    exact D_cutMoment hp n i x
  rw [hfun]
  have h₁ : Tendsto (fun n => D i p x * cut n x) atTop (𝓝 (D i p x)) := by
    simpa using (cut_limit x).const_mul (D i p x)
  have h₂ : Tendsto (fun n => p x * D i (cut n) x) atTop (𝓝 0) := by
    simpa using (D_cut_limit i x).const_mul (p x)
  simpa using h₁.add h₂

lemma D2_cutMoment_limit {p : Space d → ℝ} (hp : PolynomialMoment p)
    (i j : Fin d) (x : Space d) :
    Tendsto (fun n => D i (D j (cutMoment p n)) x) atTop (𝓝 (D i (D j p) x)) := by
  have hfun : (fun n => D i (D j (cutMoment p n)) x) = fun n =>
      D i (D j p) x * cut n x + D j p x * D i (cut n) x +
        D i p x * D j (cut n) x + p x * D i (D j (cut n)) x := by
    funext n
    exact D2_cutMoment hp n i j x
  rw [hfun]
  have h₁ : Tendsto (fun n => D i (D j p) x * cut n x) atTop
      (𝓝 (D i (D j p) x)) := by
    simpa using (cut_limit x).const_mul (D i (D j p) x)
  have h₂ : Tendsto (fun n => D j p x * D i (cut n) x) atTop (𝓝 0) :=
    by simpa using (D_cut_limit i x).const_mul (D j p x)
  have h₃ : Tendsto (fun n => D i p x * D j (cut n) x) atTop (𝓝 0) :=
    by simpa using (D_cut_limit j x).const_mul (D i p x)
  have h₄ : Tendsto (fun n => p x * D i (D j (cut n)) x) atTop (𝓝 0) :=
    by simpa using (D2_cut_limit i j x).const_mul (p x)
  have hsum : Tendsto
      (fun n => D i (D j p) x * cut n x + D j p x * D i (cut n) x +
        D i p x * D j (cut n) x + p x * D i (D j (cut n)) x) atTop
      (𝓝 (D i (D j p) x)) := by
    simpa using ((h₁.add h₂).add h₃).add h₄
  simpa using hsum

lemma finite_sum_tendsto {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ℕ → ι → ℝ) (g : ι → ℝ)
    (h : ∀ i ∈ s, Tendsto (fun n => f n i) atTop (𝓝 (g i))) :
    Tendsto (fun n => ∑ i ∈ s, f n i) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma collisionKernel_cutMoment_limit {p : Space d → ℝ} (hp : PolynomialMoment p)
    (v w : Space d) :
    Tendsto (fun n => collisionKernel (cutMoment p n) v w) atTop
      (𝓝 (collisionKernel p v w)) := by
  have hH (i j : Fin d) : Tendsto
      (fun n => tensor (v-w) i j * D i (D j (cutMoment p n)) v) atTop
      (𝓝 (tensor (v-w) i j * D i (D j p) v)) := by
    simpa using (D2_cutMoment_limit hp i j v).const_mul (tensor (v-w) i j)
  have hrow (i : Fin d) : Tendsto
      (fun n => ∑ j, tensor (v-w) i j * D i (D j (cutMoment p n)) v) atTop
      (𝓝 (∑ j, tensor (v-w) i j * D i (D j p) v)) := by
    exact finite_sum_tendsto Finset.univ
      (fun n j => tensor (v-w) i j * D i (D j (cutMoment p n)) v)
      (fun j => tensor (v-w) i j * D i (D j p) v)
      (fun j hj => hH i j)
  have hHsum : Tendsto
      (fun n => ∑ i, ∑ j, tensor (v-w) i j * D i (D j (cutMoment p n)) v) atTop
      (𝓝 (∑ i, ∑ j, tensor (v-w) i j * D i (D j p) v)) := by
    exact finite_sum_tendsto Finset.univ
      (fun n i => ∑ j, tensor (v-w) i j * D i (D j (cutMoment p n)) v)
      (fun i => ∑ j, tensor (v-w) i j * D i (D j p) v)
      (fun i hi => hrow i)
  have hG (i : Fin d) : Tendsto
      (fun n => (v i - w i) * D i (cutMoment p n) v) atTop
      (𝓝 ((v i - w i) * D i p v)) := by
    simpa using (D_cutMoment_limit hp i v).const_mul (v i - w i)
  have hGsum : Tendsto
      (fun n => ∑ i, (v i - w i) * D i (cutMoment p n) v) atTop
      (𝓝 (∑ i, (v i - w i) * D i p v)) :=
    finite_sum_tendsto Finset.univ
      (fun n i => (v i - w i) * D i (cutMoment p n) v)
      (fun i => (v i - w i) * D i p v) (fun i hi => hG i)
  simpa [collisionKernel] using hHsum.sub (hGsum.const_mul 2)

lemma growth_integrable (m : Measure (Space d)) (hm : IsFiniteMeasure m)
    (hm2 : SecondMoments m) :
    Integrable (fun z : Space d × Space d => 1 + r2 z.1 + r2 z.2) (m.prod m) := by
  let : IsFiniteMeasure m := hm
  have hconst : Integrable (fun _ : Space d × Space d => (1 : ℝ)) (m.prod m) :=
    integrable_const 1
  exact (hconst.add (hm2.total.integrable.comp_fst m)).add
    (hm2.total.integrable.comp_snd m)

lemma growth_integral (m : Measure (Space d)) (hm : IsFiniteMeasure m)
    (hm2 : SecondMoments m) :
    (∫ z : Space d × Space d, 1 + r2 z.1 + r2 z.2 ∂m.prod m) =
      mass m ^ 2 + 2 * mass m * (∫ v, r2 v ∂m) := by
  let : IsFiniteMeasure m := hm
  have hf := growth_integrable m hm hm2
  have hfst : Integrable (fun z : Space d × Space d => r2 z.1) (m.prod m) :=
    hm2.total.integrable.comp_fst m
  have hsnd : Integrable (fun z : Space d × Space d => r2 z.2) (m.prod m) :=
    hm2.total.integrable.comp_snd m
  have hconst : Integrable (fun _ : Space d × Space d => (1 : ℝ)) (m.prod m) :=
    integrable_const 1
  have houter :
      (∫ z : Space d × Space d, (1 + r2 z.1) + r2 z.2 ∂m.prod m) =
      (∫ z, (1 : ℝ) ∂m.prod m) + (∫ z, r2 z.1 ∂m.prod m) +
        ∫ z, r2 z.2 ∂m.prod m := by
    calc
      (∫ z : Space d × Space d, (1 + r2 z.1) + r2 z.2 ∂m.prod m) =
          (∫ z, 1 + r2 z.1 ∂m.prod m) + ∫ z, r2 z.2 ∂m.prod m :=
        integral_add' (hconst.add hfst) hsnd
      _ = _ := by
        congr 1
        exact integral_add' hconst hfst
  change (∫ z : Space d × Space d, (1 + r2 z.1) + r2 z.2 ∂m.prod m) = _
  rw [houter]
  have hconstInt : (∫ z : Space d × Space d, (1 : ℝ) ∂m.prod m) = mass m ^ 2 := by
    rw [integral_const]
    calc
      (m.prod m).real univ • (1 : ℝ) = (m.prod m).real univ := by simp
      _ = m.real univ * m.real univ := by
        have hset : (univ : Set (Space d × Space d)) =
            (univ : Set (Space d)) ×ˢ univ := by ext z; simp
        rw [hset]
        exact measureReal_prod_prod univ univ
      _ = mass m ^ 2 := by simp [mass, pow_two]
  have hfstInt : (∫ z : Space d × Space d, r2 z.1 ∂m.prod m) =
      (∫ v, r2 v ∂m) * mass m := by
    rw [integral_fun_fst]
    simp [mass, mul_comm]
  have hsndInt : (∫ z : Space d × Space d, r2 z.2 ∂m.prod m) =
      mass m * (∫ v, r2 v ∂m) := by
    rw [integral_fun_snd]
    simp [mass]
  rw [hconstInt, hfstInt, hsndInt]
  ring

lemma cutMoment_value_bound {p : Space d → ℝ} (hp : PolynomialMoment p)
    (n : ℕ) (x : Space d) : |cutMoment p n x| ≤ 1 + r2 x := by
  have hcut0 : 0 ≤ cut n x := bump.nonneg' _
  have hcut1 : cut n x ≤ 1 := bump.le_one
  rw [cutMoment, abs_mul, abs_of_nonneg hcut0]
  exact (mul_le_of_le_one_right (abs_nonneg _) hcut1).trans (hp.value_bound x)

lemma cutMoment_gradient_bound {p : Space d → ℝ} (hp : PolynomialMoment p)
    (C₁ : ℝ) (hC₁ : 0 ≤ C₁)
    (hb₁ : ∀ y : ℝ, |deriv (bump : ℝ → ℝ) y| ≤ C₁)
    (n : ℕ) (i : Fin d) (x : Space d) :
    |D i (cutMoment p n) x| ≤ (2 + 6 * C₁) * (1 + Real.sqrt (r2 x)) := by
  have hcut0 : 0 ≤ cut n x := bump.nonneg' _
  have hcut1 : cut n x ≤ 1 := bump.le_one
  have hgrad := cut_gradient_weighted C₁ hC₁ hb₁ n x i
  have hden : 0 < 1 + r2 x := by linarith [r2_nonneg x]
  rw [D_cutMoment hp] 
  calc
    |D i p x * cut n x + p x * D i (cut n) x| ≤
        |D i p x * cut n x| + |p x * D i (cut n) x| := abs_add_le _ _
    _ ≤ 2 * (1 + Real.sqrt (r2 x)) +
          6 * C₁ * (1 + Real.sqrt (r2 x)) := by
      apply add_le_add
      · rw [abs_mul, abs_of_nonneg hcut0]
        calc
          |D i p x| * cut n x ≤ |D i p x| * 1 :=
            mul_le_mul_of_nonneg_left hcut1 (abs_nonneg _)
          _ ≤ 2 * (1 + Real.sqrt (r2 x)) := by simpa using hp.gradient_bound i x
      · rw [abs_mul]
        have hweighted := hp.value_bound x
        have hdiv : |D i (cut n) x| ≤
            (6 * C₁ * (1 + Real.sqrt (r2 x))) / (1 + r2 x) := by
          apply (le_div_iff₀ hden).2
          nlinarith [hgrad]
        calc
          |p x| * |D i (cut n) x| ≤
              |p x| * ((6 * C₁ * (1 + Real.sqrt (r2 x))) / (1 + r2 x)) :=
            mul_le_mul_of_nonneg_left hdiv (abs_nonneg _)
          _ ≤ (1 + r2 x) *
                ((6 * C₁ * (1 + Real.sqrt (r2 x))) / (1 + r2 x)) :=
            mul_le_mul_of_nonneg_right hweighted (by positivity)
          _ = 6 * C₁ * (1 + Real.sqrt (r2 x)) := by field_simp [ne_of_gt hden]
    _ = (2 + 6 * C₁) * (1 + Real.sqrt (r2 x)) := by ring

lemma cutMoment_hessian_bound {p : Space d → ℝ} (hp : PolynomialMoment p)
    (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hb₁ : ∀ y : ℝ, |deriv (bump : ℝ → ℝ) y| ≤ C₁)
    (hb₂ : ∀ y : ℝ, |deriv (deriv (bump : ℝ → ℝ)) y| ≤ C₂)
    (n : ℕ) (i j : Fin d) (x : Space d) :
    |D i (D j (cutMoment p n)) x| ≤ 2 + 54 * C₁ + 24 * C₂ := by
  have hcut0 : 0 ≤ cut n x := bump.nonneg' _
  have hcut1 : cut n x ≤ 1 := bump.le_one
  have hgradI := cut_gradient_weighted C₁ hC₁ hb₁ n x i
  have hgradJ := cut_gradient_weighted C₁ hC₁ hb₁ n x j
  have hden : 0 < 1 + r2 x := by linarith [r2_nonneg x]
  have hroot : 0 ≤ Real.sqrt (r2 x) := Real.sqrt_nonneg _
  have hquad : (1 + Real.sqrt (r2 x)) ^ 2 ≤ 2 * (1 + r2 x) := by
    have hsq := Real.sq_sqrt (r2_nonneg x)
    nlinarith [sq_nonneg (Real.sqrt (r2 x) - 1)]
  have hdi : |D i (cut n) x| ≤
      (6 * C₁ * (1 + Real.sqrt (r2 x))) / (1 + r2 x) := by
    apply (le_div_iff₀ hden).2
    nlinarith [hgradI]
  have hdj : |D j (cut n) x| ≤
      (6 * C₁ * (1 + Real.sqrt (r2 x))) / (1 + r2 x) := by
    apply (le_div_iff₀ hden).2
    nlinarith [hgradJ]
  have hcrossI : |D j p x * D i (cut n) x| ≤ 24 * C₁ := by
    rw [abs_mul]
    calc
      |D j p x| * |D i (cut n) x| ≤
          2 * (1 + Real.sqrt (r2 x)) * |D i (cut n) x| :=
        mul_le_mul_of_nonneg_right (hp.gradient_bound j x) (abs_nonneg _)
      _ ≤ 2 * (1 + Real.sqrt (r2 x)) *
            ((6 * C₁ * (1 + Real.sqrt (r2 x))) / (1 + r2 x)) :=
        mul_le_mul_of_nonneg_left hdi (by positivity)
      _ ≤ 24 * C₁ := by
        have heq : 2 * (1 + Real.sqrt (r2 x)) *
            ((6 * C₁ * (1 + Real.sqrt (r2 x))) / (1 + r2 x)) =
            (12 * C₁ * (1 + Real.sqrt (r2 x)) ^ 2) / (1 + r2 x) := by
          field_simp [ne_of_gt hden]; ring
        rw [heq, div_le_iff₀ hden]
        nlinarith [mul_le_mul_of_nonneg_left hquad (by positivity : 0 ≤ 12 * C₁)]
  have hcrossJ : |D i p x * D j (cut n) x| ≤ 24 * C₁ := by
    rw [abs_mul]
    calc
      |D i p x| * |D j (cut n) x| ≤
          2 * (1 + Real.sqrt (r2 x)) * |D j (cut n) x| :=
        mul_le_mul_of_nonneg_right (hp.gradient_bound i x) (abs_nonneg _)
      _ ≤ 2 * (1 + Real.sqrt (r2 x)) *
            ((6 * C₁ * (1 + Real.sqrt (r2 x))) / (1 + r2 x)) :=
        mul_le_mul_of_nonneg_left hdj (by positivity)
      _ ≤ 24 * C₁ := by
        have heq : 2 * (1 + Real.sqrt (r2 x)) *
            ((6 * C₁ * (1 + Real.sqrt (r2 x))) / (1 + r2 x)) =
            (12 * C₁ * (1 + Real.sqrt (r2 x)) ^ 2) / (1 + r2 x) := by
          field_simp [ne_of_gt hden]; ring
        rw [heq, div_le_iff₀ hden]
        nlinarith [mul_le_mul_of_nonneg_left hquad (by positivity : 0 ≤ 12 * C₁)]
  have hlast : |p x * D i (D j (cut n)) x| ≤ 24 * C₂ + 6 * C₁ := by
    rw [abs_mul]
    calc
      |p x| * |D i (D j (cut n)) x| ≤
          (1 + r2 x) * |D i (D j (cut n)) x| :=
        mul_le_mul_of_nonneg_right (hp.value_bound x) (abs_nonneg _)
      _ ≤ 24 * C₂ + 6 * C₁ :=
        cut_hessian_weighted C₁ C₂ hC₁ hC₂ hb₁ hb₂ n x i j
  rw [D2_cutMoment hp]
  calc
    |D i (D j p) x * cut n x + D j p x * D i (cut n) x +
        D i p x * D j (cut n) x + p x * D i (D j (cut n)) x| ≤
      |D i (D j p) x * cut n x| + |D j p x * D i (cut n) x| +
        |D i p x * D j (cut n) x| + |p x * D i (D j (cut n)) x| := by
      let A := D i (D j p) x * cut n x
      let B := D j p x * D i (cut n) x
      let C := D i p x * D j (cut n) x
      let E := p x * D i (D j (cut n)) x
      change |((A + B) + C) + E| ≤ |A| + |B| + |C| + |E|
      calc
        |((A + B) + C) + E| ≤ |(A + B) + C| + |E| := abs_add_le _ _
        _ ≤ (|A + B| + |C|) + |E| := by
          exact add_le_add (abs_add_le (A + B) C) le_rfl
        _ ≤ ((|A| + |B|) + |C|) + |E| := by
          exact add_le_add (add_le_add (abs_add_le A B) le_rfl) le_rfl
    _ ≤ 2 + 24 * C₁ + 24 * C₁ + 24 * C₂ + 6 * C₁ := by
      have hfirst : |D i (D j p) x * cut n x| ≤ 2 := by
        rw [abs_mul, abs_of_nonneg hcut0]
        calc
          |D i (D j p) x| * cut n x ≤ |D i (D j p) x| * 1 :=
            mul_le_mul_of_nonneg_left hcut1 (abs_nonneg _)
          _ ≤ 2 := by simpa using hp.hessian_bound i j x
      linarith [hfirst, hcrossI, hcrossJ, hlast]
    _ = 2 + 54 * C₁ + 24 * C₂ := by ring

lemma r2_sub_bound (v w : Space d) :
    r2 (v - w) ≤ 2 * (r2 v + r2 w) := by
  unfold r2
  calc
    (∑ i, (v i - w i) ^ 2) ≤ ∑ i, 2 * ((v i) ^ 2 + (w i) ^ 2) := by
      apply Finset.sum_le_sum
      intro i hi
      nlinarith [sq_nonneg (v i + w i)]
    _ = 2 * (r2 v + r2 w) := by
      calc
        (∑ i, 2 * ((v i) ^ 2 + (w i) ^ 2)) =
            (∑ i, 2 * (v i) ^ 2) + ∑ i, 2 * (w i) ^ 2 := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = 2 * (∑ i, (v i) ^ 2) + 2 * (∑ i, (w i) ^ 2) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ = 2 * (r2 v + r2 w) := by
          change 2 * (∑ i, (v i) ^ 2) + 2 * (∑ i, (w i) ^ 2) =
            2 * ((∑ i, (v i) ^ 2) + (∑ i, (w i) ^ 2))
          ring

lemma tensor_bound (hd : 2 ≤ d) (z : Space d) (i j : Fin d) :
    |tensor z i j| ≤ 2 * r2 z := by
  have hR : 0 ≤ r2 z := r2_nonneg z
  have hδ : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by
    by_cases h : i = j <;> simp [h]
  have hn : |(if i = j then r2 z else 0) - z i * z j| ≤ 2 * r2 z := by
    calc
      |(if i = j then r2 z else 0) - z i * z j| ≤
          |(if i = j then r2 z else 0)| + |z i * z j| := by
        calc
          |(if i = j then r2 z else 0) - z i * z j| =
              |(if i = j then r2 z else 0) + -(z i * z j)| := by congr 1
          _ ≤ |(if i = j then r2 z else 0)| + |-(z i * z j)| := abs_add_le _ _
          _ = |(if i = j then r2 z else 0)| + |z i * z j| := by rw [abs_neg]
      _ ≤ r2 z + r2 z := by
        apply add_le_add
        · by_cases h : i = j
          · simp [h, abs_of_nonneg hR]
          · simp [h, hR]
        · rw [abs_mul]
          exact coordinate_abs_prod_le_r2 z i j
      _ = 2 * r2 z := by ring
  have ho : 1 ≤ order d := by
    unfold order
    have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  unfold tensor
  rw [abs_div, abs_of_pos (order_pos hd)]
  apply (div_le_iff₀ (order_pos hd)).2
  calc
    |(if i = j then r2 z else 0) - z i * z j| ≤ 2 * r2 z := hn
    _ ≤ (2 * r2 z) * order d := by
      calc
        2 * r2 z = (2 * r2 z) * 1 := by ring
        _ ≤ (2 * r2 z) * order d := mul_le_mul_of_nonneg_left ho (by positivity)

@[fun_prop] lemma continuous_tensor (i j : Fin d) :
    Continuous (fun z : Space d => tensor z i j) := by
  by_cases hij : i = j
  · simp [tensor, hij]
    fun_prop
  · simp [tensor, hij]
    fun_prop

lemma sqrt_cross_bound (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a + Real.sqrt b) * (1 + Real.sqrt a) ≤ 3 * (1 + a + b) := by
  have hsa : 0 ≤ Real.sqrt a := Real.sqrt_nonneg _
  have hsb : 0 ≤ Real.sqrt b := Real.sqrt_nonneg _
  have hsa2 : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha
  have hsb2 : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb
  have hsa1 : Real.sqrt a ≤ 1 + a := by nlinarith [sq_nonneg (Real.sqrt a - 1)]
  have hsb1 : Real.sqrt b ≤ 1 + b := by nlinarith [sq_nonneg (Real.sqrt b - 1)]
  have hcross : Real.sqrt a * Real.sqrt b ≤ a + b := by
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]
  nlinarith [hsa, hsb, hsa1, hsb1, hsa2, hsb2, hcross]

lemma collisionKernel_cutMoment_bound {p : Space d → ℝ} (hp : PolynomialMoment p)
    (hd : 2 ≤ d) (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hb₁ : ∀ y : ℝ, |deriv (bump : ℝ → ℝ) y| ≤ C₁)
    (hb₂ : ∀ y : ℝ, |deriv (deriv (bump : ℝ → ℝ)) y| ≤ C₂)
    (n : ℕ) (v w : Space d) :
    |collisionKernel (cutMoment p n) v w| ≤
      (4 * (d : ℝ) ^ 2 * (2 + 54 * C₁ + 24 * C₂) +
        6 * (d : ℝ) * (2 + 6 * C₁)) * (1 + r2 v + r2 w) := by
  let G := 2 + 6 * C₁
  let H := 2 + 54 * C₁ + 24 * C₂
  let Rv := r2 v
  let Rw := r2 w
  let Rz := r2 (v - w)
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hRv : 0 ≤ Rv := r2_nonneg v
  have hRw : 0 ≤ Rw := r2_nonneg w
  have hRz : 0 ≤ Rz := r2_nonneg (v - w)
  have hdiff : Rz ≤ 2 * (Rv + Rw) := r2_sub_bound v w
  have hdelta (i : Fin d) : |v i - w i| ≤ Real.sqrt Rv + Real.sqrt Rw := by
    calc
      |v i - w i| = |v i + -w i| := by congr 1
      _ ≤ |v i| + |-w i| := abs_add_le _ _
      _ = |v i| + |w i| := by rw [abs_neg]
      _ ≤ Real.sqrt Rv + Real.sqrt Rw :=
        add_le_add (coordinate_abs_le_sqrt_r2 v i) (coordinate_abs_le_sqrt_r2 w i)
  have hgradprod (i : Fin d) :
      |(v i - w i) * D i (cutMoment p n) v| ≤ 3 * G * (1 + Rv + Rw) := by
    rw [abs_mul]
    calc
      |v i - w i| * |D i (cutMoment p n) v| ≤
          (Real.sqrt Rv + Real.sqrt Rw) * |D i (cutMoment p n) v| :=
        mul_le_mul_of_nonneg_right (hdelta i) (abs_nonneg _)
      _ ≤ (Real.sqrt Rv + Real.sqrt Rw) * (G * (1 + Real.sqrt Rv)) :=
        mul_le_mul_of_nonneg_left
          (cutMoment_gradient_bound hp C₁ hC₁ hb₁ n i v) (by positivity)
      _ = G * ((Real.sqrt Rv + Real.sqrt Rw) * (1 + Real.sqrt Rv)) := by ring
      _ ≤ G * (3 * (1 + Rv + Rw)) :=
        mul_le_mul_of_nonneg_left (sqrt_cross_bound Rv Rw hRv hRw) hG
      _ = 3 * G * (1 + Rv + Rw) := by ring
  have hhessprod (i j : Fin d) :
      |tensor (v-w) i j * D i (D j (cutMoment p n)) v| ≤ 2 * Rz * H := by
    rw [abs_mul]
    calc
      |tensor (v-w) i j| * |D i (D j (cutMoment p n)) v| ≤
          |tensor (v-w) i j| * H :=
        mul_le_mul_of_nonneg_left
          (cutMoment_hessian_bound hp C₁ C₂ hC₁ hC₂ hb₁ hb₂ n i j v)
          (abs_nonneg _)
      _ ≤ 2 * Rz * H :=
        mul_le_mul_of_nonneg_right (tensor_bound hd (v-w) i j) hH
  have hhsum :
      |∑ i, ∑ j, tensor (v-w) i j * D i (D j (cutMoment p n)) v| ≤
        (d : ℝ) ^ 2 * (2 * Rz * H) := by
    calc
      |∑ i, ∑ j, tensor (v-w) i j * D i (D j (cutMoment p n)) v| ≤
          ∑ i, |∑ j, tensor (v-w) i j * D i (D j (cutMoment p n)) v| := by
        exact Finset.abs_sum_le_sum_abs
          (fun i => ∑ j, tensor (v-w) i j * D i (D j (cutMoment p n)) v) Finset.univ
      _ ≤ ∑ i, ∑ j, 2 * Rz * H := by
        apply Finset.sum_le_sum
        intro i hi
        calc
          |∑ j, tensor (v-w) i j * D i (D j (cutMoment p n)) v| ≤
              ∑ j, |tensor (v-w) i j * D i (D j (cutMoment p n)) v| :=
            Finset.abs_sum_le_sum_abs
              (fun j => tensor (v-w) i j * D i (D j (cutMoment p n)) v) Finset.univ
          _ ≤ ∑ j, 2 * Rz * H := Finset.sum_le_sum (fun j hj => hhessprod i j)
      _ = (d : ℝ) ^ 2 * (2 * Rz * H) := by
        simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hgradSum :
      |2 * ∑ i, (v i - w i) * D i (cutMoment p n) v| ≤
        6 * (d : ℝ) * G * (1 + Rv + Rw) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      2 * |∑ i, (v i - w i) * D i (cutMoment p n) v| ≤
          2 * ∑ i, |(v i - w i) * D i (cutMoment p n) v| :=
        mul_le_mul_of_nonneg_left
          (Finset.abs_sum_le_sum_abs
            (fun i => (v i - w i) * D i (cutMoment p n) v) Finset.univ) (by norm_num)
      _ ≤ 2 * ∑ i, 3 * G * (1 + Rv + Rw) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i hi => hgradprod i) (by norm_num)
      _ = 6 * (d : ℝ) * G * (1 + Rv + Rw) := by
        simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hkernel :
      |(∑ i, ∑ j, tensor (v-w) i j * D i (D j (cutMoment p n)) v) -
          2 * ∑ i, (v i-w i) * D i (cutMoment p n) v| ≤
        (d : ℝ) ^ 2 * (2 * Rz * H) + 6 * (d : ℝ) * G * (1 + Rv + Rw) := by
    calc
      |(∑ i, ∑ j, tensor (v-w) i j * D i (D j (cutMoment p n)) v) -
          2 * ∑ i, (v i-w i) * D i (cutMoment p n) v| ≤
          |∑ i, ∑ j, tensor (v-w) i j * D i (D j (cutMoment p n)) v| +
            |2 * ∑ i, (v i-w i) * D i (cutMoment p n) v| := by
        calc
          |(∑ i, ∑ j, tensor (v-w) i j * D i (D j (cutMoment p n)) v) -
              2 * ∑ i, (v i-w i) * D i (cutMoment p n) v| =
              |(∑ i, ∑ j, tensor (v-w) i j * D i (D j (cutMoment p n)) v) +
                -(2 * ∑ i, (v i-w i) * D i (cutMoment p n) v)| := by congr 1
          _ ≤ |∑ i, ∑ j, tensor (v-w) i j * D i (D j (cutMoment p n)) v| +
                |-(2 * ∑ i, (v i-w i) * D i (cutMoment p n) v)| := abs_add_le _ _
          _ = _ := by rw [abs_neg]
      _ ≤ (d : ℝ) ^ 2 * (2 * Rz * H) + 6 * (d : ℝ) * G * (1 + Rv + Rw) :=
        add_le_add hhsum hgradSum
  have hfinal :
      (d : ℝ) ^ 2 * (2 * Rz * H) + 6 * (d : ℝ) * G * (1 + Rv + Rw) ≤
        (4 * (d : ℝ) ^ 2 * H + 6 * (d : ℝ) * G) * (1 + Rv + Rw) := by
    have hbase : Rz ≤ 2 * (1 + Rv + Rw) := by nlinarith [hdiff, hRv, hRw]
    have hbase' := mul_le_mul_of_nonneg_right hbase (by positivity : 0 ≤ 2 * H)
    have hfirst : (d : ℝ)^2 * (2 * Rz * H) ≤
        (d : ℝ)^2 * (4 * (1 + Rv + Rw) * H) := by
      calc
        (d : ℝ)^2 * (2 * Rz * H) = (d : ℝ)^2 * (Rz * (2 * H)) := by ring
        _ ≤ (d : ℝ)^2 * (2 * (1 + Rv + Rw) * (2 * H)) :=
          mul_le_mul_of_nonneg_left (by nlinarith [hbase']) (by positivity)
        _ = (d : ℝ)^2 * (4 * (1 + Rv + Rw) * H) := by ring
    calc
      (d : ℝ)^2 * (2 * Rz * H) + 6 * (d : ℝ) * G * (1 + Rv + Rw) ≤
          (d : ℝ)^2 * (4 * (1 + Rv + Rw) * H) +
            6 * (d : ℝ) * G * (1 + Rv + Rw) := add_le_add hfirst le_rfl
      _ = (4 * (d : ℝ) ^ 2 * H + 6 * (d : ℝ) * G) * (1 + Rv + Rw) := by ring
  simpa [collisionKernel, G, H, Rv, Rw, Rz] using hkernel.trans hfinal

theorem pairing_cutMoment_tendsto {p : Space d → ℝ} (hp : PolynomialMoment p)
    (m : Measure (Space d)) (hm : IsFiniteMeasure m) (hm2 : SecondMoments m) :
    Tendsto (fun n => pairing m (cutMoment p n)) atTop (𝓝 (pairing m p)) := by
  let : IsFiniteMeasure m := hm
  let B : Space d → ℝ := fun x => 1 + r2 x
  have hB : Integrable B m := (integrable_const 1).add hm2.total.integrable
  have hF : ∀ n, AEStronglyMeasurable (cutMoment p n) m := by
    intro n
    exact (smooth_cutMoment hp n).continuous.aestronglyMeasurable
  have hbound : ∀ n, ∀ᵐ x ∂m, ‖cutMoment p n x‖ ≤ B x := by
    intro n
    filter_upwards [] with x
    simpa [B, Real.norm_eq_abs] using cutMoment_value_bound hp n x
  have hlim : ∀ᵐ x ∂m, Tendsto (fun n => cutMoment p n x) atTop (𝓝 (p x)) := by
    filter_upwards [] with x
    exact cutMoment_limit hp x
  simpa [pairing] using tendsto_integral_of_dominated_convergence B hF hB hbound hlim

theorem collision_cutMoment_abs_bound {p : Space d → ℝ} (hp : PolynomialMoment p)
    (hd : 2 ≤ d) (m : Measure (Space d)) (hm : IsFiniteMeasure m)
    (hm2 : SecondMoments m) (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hb₁ : ∀ y : ℝ, |deriv (bump : ℝ → ℝ) y| ≤ C₁)
    (hb₂ : ∀ y : ℝ, |deriv (deriv (bump : ℝ → ℝ)) y| ≤ C₂)
    (n : ℕ)
    (hi : Integrable (fun z : Space d × Space d =>
      collisionKernel (cutMoment p n) z.1 z.2) (m.prod m)) :
    |collision m (cutMoment p n)| ≤
      (4 * (d : ℝ)^2 * (2 + 54 * C₁ + 24 * C₂) +
        6 * (d : ℝ) * (2 + 6 * C₁)) *
        (mass m ^ 2 + 2 * mass m * (∫ v, r2 v ∂m)) := by
  let : IsFiniteMeasure m := hm
  let K : ℝ := 4 * (d : ℝ)^2 * (2 + 54 * C₁ + 24 * C₂) +
    6 * (d : ℝ) * (2 + 6 * C₁)
  let B : Space d × Space d → ℝ := fun z => K * (1 + r2 z.1 + r2 z.2)
  have hB : Integrable B (m.prod m) := (growth_integrable m hm hm2).const_mul K
  have hbound : ∀ᵐ z ∂m.prod m,
      ‖collisionKernel (cutMoment p n) z.1 z.2‖ ≤ B z := by
    filter_upwards [] with z
    have h := collisionKernel_cutMoment_bound hp hd C₁ C₂ hC₁ hC₂ hb₁ hb₂ n z.1 z.2
    simpa [B, K, Real.norm_eq_abs] using h
  calc
    |collision m (cutMoment p n)| =
        ‖∫ z : Space d × Space d,
          collisionKernel (cutMoment p n) z.1 z.2 ∂m.prod m‖ := by
      simp [collision, Real.norm_eq_abs]
    _ ≤ ∫ z, ‖collisionKernel (cutMoment p n) z.1 z.2‖ ∂m.prod m :=
      norm_integral_le_integral_norm (fun z : Space d × Space d =>
        collisionKernel (cutMoment p n) z.1 z.2)
    _ ≤ ∫ z, B z ∂m.prod m := integral_mono_ae hi.norm hB hbound
    _ = K * (mass m ^ 2 + 2 * mass m * ∫ v, r2 v ∂m) := by
      rw [integral_const_mul, growth_integral m hm hm2]
    _ = _ := by rfl

theorem collision_cutMoment_tendsto {p : Space d → ℝ} (hp : PolynomialMoment p)
    (hd : 2 ≤ d) (m : Measure (Space d)) (hm : IsFiniteMeasure m)
    (hm2 : SecondMoments m) (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hb₁ : ∀ y : ℝ, |deriv (bump : ℝ → ℝ) y| ≤ C₁)
    (hb₂ : ∀ y : ℝ, |deriv (deriv (bump : ℝ → ℝ)) y| ≤ C₂) :
    Tendsto (fun n => collision m (cutMoment p n)) atTop (𝓝 (collision m p)) := by
  let : IsFiniteMeasure m := hm
  let K : ℝ := 4 * (d : ℝ)^2 * (2 + 54 * C₁ + 24 * C₂) +
    6 * (d : ℝ) * (2 + 6 * C₁)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let B : Space d × Space d → ℝ := fun z => K * (1 + r2 z.1 + r2 z.2)
  have hB : Integrable B (m.prod m) :=
    (growth_integrable m hm hm2).const_mul K
  have hBound : ∀ n, ∀ᵐ z ∂m.prod m,
      ‖collisionKernel (cutMoment p n) z.1 z.2‖ ≤ B z := by
    intro n
    filter_upwards [] with z
    have hb := collisionKernel_cutMoment_bound hp hd C₁ C₂ hC₁ hC₂ hb₁ hb₂ n z.1 z.2
    simpa [B, K, Real.norm_eq_abs] using hb
  have hF_int : ∀ n, Integrable
      (fun z : Space d × Space d => collisionKernel (cutMoment p n) z.1 z.2) (m.prod m) := by
    intro n
    let φ := cutMoment p n
    have hφ : ContDiff ℝ ∞ φ := smooth_cutMoment hp n
    have hcont : Continuous
        (fun z : Space d × Space d => collisionKernel φ z.1 z.2) := by
      have hH : Continuous (fun z : Space d × Space d =>
          ∑ i, ∑ j, tensor (z.1-z.2) i j * D i (D j φ) z.1) := by
        apply continuous_finsetSum Finset.univ
        intro i hi
        apply continuous_finsetSum Finset.univ
        intro j hj
        exact ((continuous_tensor i j).comp (continuous_fst.sub continuous_snd)).mul
          ((smooth_D i (smooth_D j hφ)).continuous.comp continuous_fst)
      have hG : Continuous (fun z : Space d × Space d =>
          ∑ i, (z.1 i-z.2 i) * D i φ z.1) := by
        apply continuous_finsetSum Finset.univ
        intro i hi
        exact (((continuous_apply i).comp continuous_fst).sub
          ((continuous_apply i).comp continuous_snd)).mul
            ((smooth_D i hφ).continuous.comp continuous_fst)
      change Continuous (fun z : Space d × Space d =>
        (∑ i, ∑ j, tensor (z.1-z.2) i j * D i (D j φ) z.1) -
          2 * ∑ i, (z.1 i-z.2 i) * D i φ z.1)
      exact hH.sub (hG.const_mul 2)
    apply hB.mono' hcont.aestronglyMeasurable
    filter_upwards [hBound n] with z hz
    simpa [Real.norm_eq_abs] using hz
  have hF_meas : ∀ n, AEStronglyMeasurable
      (fun z : Space d × Space d => collisionKernel (cutMoment p n) z.1 z.2) (m.prod m) :=
    fun n => (hF_int n).aestronglyMeasurable
  have hlim : ∀ᵐ z ∂m.prod m,
      Tendsto (fun n => collisionKernel (cutMoment p n) z.1 z.2) atTop
        (𝓝 (collisionKernel p z.1 z.2)) := by
    filter_upwards [] with z
    exact collisionKernel_cutMoment_limit hp z.1 z.2
  simpa [collision] using
    (tendsto_integral_of_dominated_convergence (μ := m.prod m) B hF_meas hB hBound hlim)

theorem collision_cutMoment_time_bound {p : Space d → ℝ} (hp : PolynomialMoment p)
    (h : Weak μ) {b : ℝ} (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 b,
      ∀ n, |collision (μ t) (cutMoment p n)| ≤ C := by
  obtain ⟨Cm, hCm⟩ := mass_bounded h hb
  obtain ⟨Cr, hCr⟩ := h.bounded b hb
  have hCm0 : 0 ≤ Cm := by
    have hm := hCm 0 ⟨le_rfl, hb⟩
    have hm0 : 0 ≤ mass (μ 0) := by
      simp only [mass]
      exact measureReal_nonneg
    linarith
  have hCr0 : 0 ≤ Cr := by
    have hm := hCr 0 ⟨le_rfl, hb⟩
    have hr0 : 0 ≤ ∫ v, r2 v ∂μ 0 :=
      integral_nonneg (fun v => r2_nonneg v)
    linarith
  obtain ⟨C₁, C₂, hC₁, hC₂, hb₁, hb₂⟩ := bump_first_second_bounds
  let K : ℝ := 4 * (d : ℝ)^2 * (2 + 54 * C₁ + 24 * C₂) +
    6 * (d : ℝ) * (2 + 6 * C₁)
  let C : ℝ := K * (Cm^2 + 2 * Cm * Cr)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨C, mul_nonneg hK (by positivity), ?_⟩
  intro t ht n
  have ht0 : 0 ≤ t := ht.1
  have hmass0 : 0 ≤ mass (μ t) := by
    simp only [mass]
    exact measureReal_nonneg
  have hr0 : 0 ≤ ∫ v, r2 v ∂μ t := integral_nonneg (fun v => r2_nonneg v)
  have hmass := hCm t ht
  have hsecond := hCr t ht
  have hm2 := h.second t ht0
  have hi := h.absolute (cutMoment p n) (smooth_cutMoment hp n)
    (compact_cutMoment p n) t ht0
  have hbase : mass (μ t)^2 + 2 * mass (μ t) * (∫ v, r2 v ∂μ t) ≤
      Cm^2 + 2 * Cm * Cr := by
    have hsquare : mass (μ t)^2 ≤ Cm^2 :=
      (sq_le_sq).2 (by rw [abs_of_nonneg hmass0, abs_of_nonneg hCm0]; exact hmass)
    have hprod : mass (μ t) * (∫ v, r2 v ∂μ t) ≤ Cm * Cr :=
      mul_le_mul hmass hsecond hr0 hCm0
    nlinarith
  have hraw := collision_cutMoment_abs_bound hp h.dim (μ t) (h.finite t ht0)
    hm2 C₁ C₂ hC₁ hC₂ hb₁ hb₂ n hi
  have hfinal := mul_le_mul_of_nonneg_left hbase hK
  simpa [C, K] using hraw.trans hfinal

/-- The compactly supported weak balance extends to each polynomial moment of degree at most two. -/
theorem polynomial_balance {p : Space d → ℝ} (hp : PolynomialMoment p)
    (h : Weak μ) {b : ℝ} (hb : 0 ≤ b) :
    pairing (μ b) p - pairing (μ 0) p =
      ∫ t in Icc 0 b, collision (μ t) p := by
  obtain ⟨C, hC, hbound⟩ := collision_cutMoment_time_bound hp h hb
  obtain ⟨C₁, C₂, hC₁, hC₂, hb₁, hb₂⟩ := bump_first_second_bounds
  have hCint : IntegrableOn (fun _ : ℝ => C) (Icc 0 b) volume :=
    integrableOn_const
  have hTendsto : Tendsto
      (fun n => ∫ t in Icc 0 b, collision (μ t) (cutMoment p n)) atTop
      (𝓝 (∫ t in Icc 0 b, collision (μ t) p)) := by
    apply tendsto_integral_of_dominated_convergence (μ := volume.restrict (Icc 0 b))
      (fun _ : ℝ => C)
    · intro n
      let F : ℝ → ℝ := fun t => pairing (μ t) (cutMoment p n)
      have hFc : ContinuousOn F (Ici (0 : ℝ)) := by
        apply h.cont
        · exact (smooth_cutMoment hp n).continuous
        · exact compact_cutMoment p n
      exact (h.equation (cutMoment p n) (smooth_cutMoment hp n)
        (compact_cutMoment p n)).measurable hFc
    · exact hCint
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have htn := hbound t ht n
      simpa [Real.norm_eq_abs] using htn
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have ht0 : 0 ≤ t := ht.1
      have hm := h.finite t ht0
      have hm2 := h.second t ht0
      exact collision_cutMoment_tendsto hp h.dim (μ t) hm hm2 C₁ C₂ hC₁ hC₂ hb₁ hb₂
  have hbalance : ∀ n,
      pairing (μ b) (cutMoment p n) - pairing (μ 0) (cutMoment p n) =
        ∫ t in Icc 0 b, collision (μ t) (cutMoment p n) := by
    intro n
    let F : ℝ → ℝ := fun t => pairing (μ t) (cutMoment p n)
    have hFc : ContinuousOn F (Ici (0 : ℝ)) := by
      apply h.cont
      · exact (smooth_cutMoment hp n).continuous
      · exact compact_cutMoment p n
    have heq := h.equation (cutMoment p n) (smooth_cutMoment hp n)
      (compact_cutMoment p n)
    have hGn : IntegrableOn (fun t => collision (μ t) (cutMoment p n)) (Icc 0 b) := by
      apply heq.integrable_bound hFc
      intro t ht
      have htn := hbound t ht n
      simpa [Real.norm_eq_abs] using htn
    simpa [F] using heq.balance_zero hFc hb hGn
  have hEndB := pairing_cutMoment_tendsto hp (μ b) (h.finite b hb) (h.second b hb)
  have hEnd0 := pairing_cutMoment_tendsto hp (μ 0) (h.finite 0 le_rfl) (h.second 0 le_rfl)
  have hEnds : Tendsto
      (fun n => pairing (μ b) (cutMoment p n) - pairing (μ 0) (cutMoment p n)) atTop
      (𝓝 (pairing (μ b) p - pairing (μ 0) p)) := hEndB.sub hEnd0
  have hInts : Tendsto
      (fun n => ∫ t in Icc 0 b, collision (μ t) (cutMoment p n)) atTop
      (𝓝 (∫ t in Icc 0 b, collision (μ t) p)) := hTendsto
  have heqLimit : Tendsto
      (fun n => pairing (μ b) (cutMoment p n) - pairing (μ 0) (cutMoment p n)) atTop
      (𝓝 (∫ t in Icc 0 b, collision (μ t) p)) := by
    exact hInts.congr' (Eventually.of_forall fun n => (hbalance n).symm)
  exact tendsto_nhds_unique hEnds heqLimit

theorem mass_eq (h : Weak μ) {t : ℝ} (ht : 0 ≤ t) :
    mass (μ t) = mass (μ 0) := by
  have hbal := polynomial_balance oneMoment_spec h ht
  have hz : (∫ s in Icc 0 t, collision (μ s) (oneMoment (d := d))) = 0 := by
    calc
      (∫ s in Icc 0 t, collision (μ s) (oneMoment (d := d))) =
          ∫ s in Icc 0 t, (0 : ℝ) := by
            apply integral_congr_ae
            filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            exact collision_one (μ s)
      _ = 0 := by simp
  rw [hz] at hbal
  have hpair : mass (μ t) - mass (μ 0) = 0 := by
    simpa [mass, pairing, oneMoment] using hbal
  linarith

theorem firstMoment_eq (h : Weak μ) {t : ℝ} (ht : 0 ≤ t) (i : Fin d) :
    firstMoment (μ t) i = firstMoment (μ 0) i := by
  have hbal := polynomial_balance (coordinateMoment_spec i) h ht
  have hz : (∫ s in Icc 0 t, collision (μ s) (coordinateMoment i)) = 0 := by
    calc
      (∫ s in Icc 0 t, collision (μ s) (coordinateMoment i)) =
          ∫ s in Icc 0 t, (0 : ℝ) := by
            apply integral_congr_ae
            filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            let : IsFiniteMeasure (μ s) := h.finite s hs.1
            exact collision_coord (h.second s hs.1) i
      _ = 0 := by simp
  rw [hz] at hbal
  have hpair : firstMoment (μ t) i - firstMoment (μ 0) i = 0 := by
    simpa [firstMoment, pairing, coordinateMoment] using hbal
  linarith


end
end Landau.Velocity.Conservation
