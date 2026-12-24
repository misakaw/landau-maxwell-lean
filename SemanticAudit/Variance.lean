module

public import Landau.Paper

@[expose] public section
namespace Landau.Velocity.ArticleFlow
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
variable {d : ℕ} {s : ℝ} {u : ℝ}

theorem variance_gauss_scale (hu : 0 < u) (z : Landau.Velocity.Space d) :
    Landau.Velocity.gauss u z = (Real.sqrt u ^ d)⁻¹ *
      Landau.Velocity.gauss 1 ((Real.sqrt u)⁻¹ • z) := by
  have h := Landau.Velocity.gauss_dilate hu ((Real.sqrt u)⁻¹ • z)
  simpa [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hu).ne'] using h

theorem variance_affine_smul_D (i : Fin d) (a : ℝ) (g : Landau.Velocity.Space d → ℝ)
    (hg : ContDiff ℝ ∞ g) (z : Landau.Velocity.Space d) :
    Landau.Velocity.D i (fun w => g (a • w)) z = a * Landau.Velocity.D i g (a • z) := by
  simpa using Landau.Velocity.D_affine i 0 z a hg

theorem variance_second_scale (i : Fin d) (hu : 0 < u) (z : Landau.Velocity.Space d) :
    Landau.Velocity.D i (Landau.Velocity.D i (Landau.Velocity.gauss u)) z =
      (Real.sqrt u ^ d)⁻¹ * u⁻¹ *
        Landau.Velocity.D i (Landau.Velocity.D i (Landau.Velocity.gauss 1))
          ((Real.sqrt u)⁻¹ • z) := by
  let a : ℝ := Real.sqrt u
  let c : ℝ := (Real.sqrt u ^ d)⁻¹
  have hfun : Landau.Velocity.gauss u = fun (w : Landau.Velocity.Space d) => c *
      Landau.Velocity.gauss 1 (a⁻¹ • w) := by
    funext w
    exact variance_gauss_scale hu w
  have hD : Landau.Velocity.D i (fun (w : Landau.Velocity.Space d) => c *
      Landau.Velocity.gauss 1 (a⁻¹ • w)) =
      fun (w : Landau.Velocity.Space d) => c * a⁻¹ *
        Landau.Velocity.D i (Landau.Velocity.gauss 1) (a⁻¹ • w) := by
    funext w
    rw [Landau.Velocity.D_mul i w contDiff_const (by fun_prop)]
    simp only [Landau.Velocity.D_const, zero_mul, zero_add]
    rw [variance_affine_smul_D i a⁻¹ (Landau.Velocity.gauss 1) (Landau.Velocity.smooth_gauss 1) w]
    ring
  rw [hfun, hD]
  rw [Landau.Velocity.D_mul i z contDiff_const (by fun_prop)]
  simp only [Landau.Velocity.D_const, zero_mul, zero_add]
  rw [variance_affine_smul_D i a⁻¹ (Landau.Velocity.D i (Landau.Velocity.gauss 1))
    (Landau.Velocity.smooth_D i (Landau.Velocity.smooth_gauss 1)) z]
  have ha : a ^ 2 = u := by dsimp [a]; exact Real.sq_sqrt hu.le
  change c * a⁻¹ * (a⁻¹ * Landau.Velocity.D i (Landau.Velocity.D i (Landau.Velocity.gauss 1)) (a⁻¹ • z)) =
    c * u⁻¹ * Landau.Velocity.D i (Landau.Velocity.D i (Landau.Velocity.gauss 1)) (a⁻¹ • z)
  calc
    _ = c * (a⁻¹ * a⁻¹) * Landau.Velocity.D i (Landau.Velocity.D i (Landau.Velocity.gauss 1)) (a⁻¹ • z) := by ring
    _ = c * a⁻¹ ^ 2 * Landau.Velocity.D i (Landau.Velocity.D i (Landau.Velocity.gauss 1)) (a⁻¹ • z) := by rw [pow_two]
    _ = _ := by rw [show a⁻¹ ^ 2 = (a ^ 2)⁻¹ by simp, ha]
theorem variance_second_local_bound (hs : 0 < s) (i : Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, s/2 < u → ∀ z : Landau.Velocity.Space d,
      ‖Landau.Velocity.D i (Landau.Velocity.D i (Landau.Velocity.gauss u)) z‖ ≤ C := by
  have hq : 0 < s/2 := by linarith
  obtain ⟨B, hB, hbound⟩ :=
    (((Landau.Velocity.GaussTerm.normal (d := d) (by norm_num : (0:ℝ) < 1)).partialD i).partialD i).bounded
  let K : ℝ := (Real.sqrt (s/2) ^ d)⁻¹ * (s/2)⁻¹
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K * B, mul_nonneg hK hB, ?_⟩
  intro u hu z
  have hu0 : 0 < u := by linarith
  have hroot : Real.sqrt (s/2) ≤ Real.sqrt u := Real.sqrt_le_sqrt (le_of_lt hu)
  have hpow : Real.sqrt (s/2) ^ d ≤ Real.sqrt u ^ d :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot _
  have hcoef : (Real.sqrt u ^ d)⁻¹ * u⁻¹ ≤ K := by
    dsimp [K]
    have h1 : (Real.sqrt u ^ d)⁻¹ ≤ (Real.sqrt (s/2) ^ d)⁻¹ := by
      simpa [one_div] using
        (one_div_le_one_div_of_le (pow_pos (Real.sqrt_pos.mpr hq) _) hpow)
    have h2 : u⁻¹ ≤ (s/2)⁻¹ := by
      simpa [one_div] using one_div_le_one_div_of_le hq (le_of_lt hu)
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  rw [variance_second_scale i hu0 z]
  calc
    ‖(Real.sqrt u ^ d)⁻¹ * u⁻¹ *
        Landau.Velocity.D i (Landau.Velocity.D i (Landau.Velocity.gauss 1))
          ((Real.sqrt u)⁻¹ • z)‖ =
      ((Real.sqrt u ^ d)⁻¹ * u⁻¹) *
        ‖Landau.Velocity.D i (Landau.Velocity.D i (Landau.Velocity.gauss 1))
          ((Real.sqrt u)⁻¹ • z)‖ := by
      rw [norm_mul, norm_mul]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      rw [abs_of_pos (by positivity : 0 < (Real.sqrt u ^ d)⁻¹),
        abs_of_pos (by positivity : 0 < u⁻¹)]
    _ ≤ K * B := by
      exact (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hbound _) hK)
theorem variance_gauss_trace (u : ℝ) (z : Landau.Velocity.Space d) :
    Landau.Velocity.gauss u z *
        (Landau.Velocity.r2 z / (2*u^2) - (d:ℝ)/(2*u)) =
      (1/2 : ℝ) * ∑ j : Fin d,
        Landau.Velocity.D j (Landau.Velocity.D j (Landau.Velocity.gauss u)) z := by
  have htr : (∑ j : Fin d, Landau.Velocity.normalSecond u j j z) =
      Landau.Velocity.r2 z / u^2 - (d:ℝ)/u := by
    simp_rw [Landau.Velocity.normalSecond, Landau.Velocity.normalScore]
    simp only [ite_true, mul_one]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    unfold Landau.Velocity.r2
    have hsq : (∑ j : Fin d, (-u⁻¹ * z j) * (-u⁻¹ * z j)) =
        (∑ j : Fin d, (z j)^2) * u⁻¹ ^ 2 := by
      calc
        _ = ∑ j : Fin d, (z j)^2 * u⁻¹ ^ 2 := by
          apply Finset.sum_congr rfl
          intro j hj
          ring
        _ = _ := by rw [Finset.sum_mul]
    rw [hsq]
    simp only [div_eq_mul_inv]
    rw [show u⁻¹ ^ 2 = (u^2)⁻¹ by simp [inv_pow]]
  simp_rw [Landau.Velocity.second_gauss]
  rw [← Finset.sum_mul, htr]
  ring
theorem variance_prefactor_deriv {n : ℕ} (hs : 0 < s) :
    HasDerivAt (fun w : ℝ => (Real.sqrt (Real.pi * (2*w)))⁻¹ ^ n)
      (- (n:ℝ)/(2*s) * ((Real.sqrt (Real.pi * (2*s)))⁻¹ ^ n)) s := by
  have hlin : HasDerivAt (fun w : ℝ => Real.pi * (2*w)) (Real.pi*2) s := by
    simpa using ((hasDerivAt_id' s).const_mul (2:ℝ)).const_mul Real.pi
  have hroot : HasDerivAt (fun w : ℝ => Real.sqrt (Real.pi*(2*w)))
      ((Real.pi*2)/(2*Real.sqrt (Real.pi*(2*s)))) s := by
    simpa using hlin.sqrt (by positivity)
  have hcoeff : -(Real.pi*2/(2*Real.sqrt (Real.pi*(2*s)))) /
      (Real.sqrt (Real.pi*(2*s)))^2 =
      -(1/(2*s)) * (Real.sqrt (Real.pi*(2*s)))⁻¹ := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have hinv0 := hroot.inv (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
  have hinv : HasDerivAt (fun w : ℝ => (Real.sqrt (Real.pi*(2*w)))⁻¹)
      (-(1/(2*s)) * (Real.sqrt (Real.pi*(2*s)))⁻¹) s := by
    convert hinv0 using 1
    exact hcoeff.symm
  have hp := hinv.pow n
  by_cases hd : n = 0
  · subst n
    simpa using (hasDerivAt_const s (1:ℝ))
  · have hdpos : (0 : ℕ) < n := Nat.pos_of_ne_zero hd
    have hpow : (Real.sqrt (Real.pi*(2*s)))⁻¹ ^ (n-1) *
        (Real.sqrt (Real.pi*(2*s)))⁻¹ = (Real.sqrt (Real.pi*(2*s)))⁻¹ ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.succ_le_iff.mpr hdpos)]
    have hval : (n:ℝ) * (Real.sqrt (Real.pi*(2*s)))⁻¹ ^ (n-1) *
        (-(1/(2*s)) * (Real.sqrt (Real.pi*(2*s)))⁻¹) =
        -(n:ℝ)/(2*s) * (Real.sqrt (Real.pi*(2*s)))⁻¹ ^ n := by
      calc
        _ = -(n:ℝ)/(2*s) *
            ((Real.sqrt (Real.pi*(2*s)))⁻¹ ^ (n-1) * (Real.sqrt (Real.pi*(2*s)))⁻¹) := by ring
        _ = _ := by rw [hpow]
    convert hp using 1
    exact hval.symm

theorem variance_gauss_deriv (z : Landau.Velocity.Space d) (hs : 0 < s) :
    HasDerivAt (fun w => Landau.Velocity.gauss w z)
      (Landau.Velocity.gauss s z *
        (Landau.Velocity.r2 z / (2*s^2) - (d:ℝ)/(2*s))) s := by
  have hInv : HasDerivAt (fun w : ℝ => w⁻¹) (-1/s^2) s := by
    exact (hasDerivAt_id' s).inv hs.ne'
  have hArg : HasDerivAt (fun w : ℝ => -Landau.Velocity.r2 z/(2*w))
      (Landau.Velocity.r2 z/(2*s^2)) s := by
    convert hInv.const_mul (-(Landau.Velocity.r2 z)/2) using 1
    field_simp
    ring
  have hExp := hArg.exp
  have hA := variance_prefactor_deriv (n := d) hs
  unfold Landau.Velocity.gauss
  convert hA.mul hExp using 1
  field_simp [ne_of_gt hs]
  ring

theorem variance_kernel_deriv (r : ℝ) (x y : Landau.Velocity.Space d) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun w => Landau.Velocity.kernel r w x y)
      ((1/2 : ℝ) * ∑ j : Fin d,
        Landau.Velocity.D j (Landau.Velocity.D j
          (fun z => Landau.Velocity.kernel r u z y)) x) u := by
  have hg := variance_gauss_deriv (d := d) (z := x-r • y) hu
  convert hg using 1
  · rfl
  · simp_rw [Landau.Velocity.DD_kernel_left]
    exact (variance_gauss_trace u (x-r • y)).symm











theorem variance_deriv {d : ℕ} (μ : MeasureTheory.Measure (Landau.Velocity.Space d))
    [MeasureTheory.IsFiniteMeasure μ] (r : ℝ) (x : Landau.Velocity.Space d) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun w => Landau.Velocity.mix μ r w x)
      ((1/2 : ℝ) * ∑ i : Fin d,
        Landau.Velocity.D i (Landau.Velocity.D i (Landau.Velocity.mix μ r s)) x) s := by
  choose C hC0 hC using fun i : Fin d => variance_second_local_bound (s := s) hs i
  let B : ℝ := (1/2 : ℝ) * ∑ i : Fin d, C i
  have hB : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i hi => hC0 i)
  have hbound : ∀ y u, s/2 < u →
      ‖(1/2 : ℝ) * ∑ i : Fin d,
        Landau.Velocity.D i (Landau.Velocity.D i
          (fun z => Landau.Velocity.kernel r u z y)) x‖ ≤ B := by
    intro y u hu
    calc
      ‖(1/2 : ℝ) * ∑ i : Fin d,
          Landau.Velocity.D i (Landau.Velocity.D i
            (fun z => Landau.Velocity.kernel r u z y)) x‖ =
          (1/2 : ℝ) * ‖∑ i : Fin d,
            Landau.Velocity.D i (Landau.Velocity.D i
              (fun z => Landau.Velocity.kernel r u z y)) x‖ := by
        rw [norm_mul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      _ ≤ (1/2 : ℝ) * ∑ i : Fin d,
          ‖Landau.Velocity.D i (Landau.Velocity.D i
            (fun z => Landau.Velocity.kernel r u z y)) x‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
      _ ≤ B := by
        dsimp [B]
        apply mul_le_mul_of_nonneg_left
        · apply Finset.sum_le_sum
          intro i hi
          rw [Landau.Velocity.DD_kernel_left]
          exact hC i u hu (x-r • y)
        · norm_num
  have hn : Set.Ioo (s/2) (3*s/2) ∈ 𝓝 s := by
    have hsIoo : s ∈ Set.Ioo (s/2) (3*s/2) := by constructor <;> linarith
    exact isOpen_Ioo.mem_nhds hsIoo
  have hcont : Continuous (fun y : Landau.Velocity.Space d =>
      (1/2 : ℝ) * ∑ i : Fin d,
        Landau.Velocity.D i (Landau.Velocity.D i
          (fun z => Landau.Velocity.kernel r s z y)) x) := by
    simp_rw [Landau.Velocity.DD_kernel_left]
    fun_prop
  have htrace : Landau.Velocity.Mean μ
      (∑ i : Fin d, Landau.Velocity.D i (Landau.Velocity.D i
        (Landau.Velocity.mix μ r s)) x)
      (fun y => ∑ i : Fin d,
        Landau.Velocity.D i (Landau.Velocity.D i
          (fun z => Landau.Velocity.kernel r s z y)) x) := by
    exact Landau.Velocity.Mean.univ fun i =>
      Landau.Velocity.mean_DD_kernel (x := x) (μ := μ) (r := r) i i hs
  have hval := (htrace.scale (1/2 : ℝ)).value
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u y => Landau.Velocity.kernel r u x y)
    (F' := fun u y => (1/2 : ℝ) * ∑ i : Fin d,
      Landau.Velocity.D i (Landau.Velocity.D i
        (fun z => Landau.Velocity.kernel r u z y)) x) hn
    (.of_forall fun u => (Landau.Velocity.smooth_kernel_right x r u).continuous.aestronglyMeasurable)
    (Landau.Velocity.integrable_kernel_right x r μ hs)
    hcont.aestronglyMeasurable
    (ae_of_all _ fun y u hu => hbound y u hu.1)
    (integrable_const B)
    (ae_of_all _ fun y u hu =>
      variance_kernel_deriv r x y (by linarith [hu.1]))
  change HasDerivAt (fun u => ∫ y, Landau.Velocity.kernel r u x y ∂μ)
      ((1/2 : ℝ) * ∑ i : Fin d,
        Landau.Velocity.D i (Landau.Velocity.D i (Landau.Velocity.mix μ r s)) x) s
  convert hi.2 using 1
  exact hval.symm
end
end Landau.Velocity.ArticleFlow
