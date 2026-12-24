module

public import Landau.Results

@[expose] public section

namespace Landau.Velocity.Escape
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ}

def denominator (i : Fin d) (n : ℕ) (x : Space d) : ℝ :=
  1 + (1 / ((n : ℝ) + 1)) * (x i)^2

def test (i : Fin d) (n : ℕ) (x : Space d) : ℝ :=
  x i / (1 + (1 / ((n : ℝ) + 1)) * (x i)^2)

def slopeTest (i : Fin d) (n : ℕ) (x : Space d) := D i (test i n) x

theorem denominator_pos (i : Fin d) (n : ℕ) (x : Space d) : 0 < denominator i n x := by
  unfold denominator
  positivity

theorem denominator_smooth (i : Fin d) (n : ℕ) :
    ContDiff ℝ ∞ (denominator i n) := by
  unfold denominator
  fun_prop

theorem test_smooth (i : Fin d) (n : ℕ) : ContDiff ℝ ∞ (test i n) := by
  unfold test
  apply (contDiff_apply ℝ (fun _ : Fin d => ℝ) i).div
  · fun_prop
  · intro x
    have hx : 0 ≤ (1 / ((n : ℝ) + 1)) * (x i)^2 := by positivity
    linarith

theorem test_continuous (i : Fin d) (n : ℕ) : Continuous (test i n) :=
  (test_smooth i n).continuous

theorem slope_formula (i : Fin d) (n : ℕ) (x : Space d) :
    slopeTest i n x =
      (1 - (1 / ((n : ℝ) + 1)) * (x i)^2) /
        (1 + (1 / ((n : ℝ) + 1)) * (x i)^2)^2 := by
  let c : ℝ := 1 / ((n : ℝ) + 1)
  let den : Space d → ℝ := denominator i n
  have hden : ContDiff ℝ ∞ den := denominator_smooth i n
  have hden_inv : ContDiff ℝ ∞ (fun y => (den y)⁻¹) :=
    hden.inv (fun y => (denominator_pos i n y).ne')
  have htest : test i n = fun y => y i * (den y)⁻¹ := by
    funext y
    simp [test, den, denominator, div_eq_mul_inv]
  have hdenD : D i den x = 2 * c * x i := by
    change D i (fun y => 1 + c * (y i)^2) x = _
    rw [D_add i x (by fun_prop) (by fun_prop)]
    rw [D_mul i x contDiff_const (by fun_prop)]
    rw [D_pow i x (by fun_prop)]
    simp [D_const, D_coord]
    ring
  have hden_invD : D i (fun y => (den y)⁻¹) x = -(D i den x) / (den x)^2 := by
    have hprod : (fun y => den y * (den y)⁻¹) = fun _ : Space d => (1 : ℝ) := by
      funext y
      exact mul_inv_cancel₀ (show den y ≠ 0 from (denominator_pos i n y).ne')
    have hz : D i (fun y => den y * (den y)⁻¹) x = 0 := by
      rw [hprod]
      exact D_const i x 1
    have hp := D_mul i x hden hden_inv
    rw [hz] at hp
    have hx : den x ≠ 0 := (denominator_pos i n x).ne'
    field_simp [hx] at hp ⊢
    linarith
  rw [slopeTest, htest]
  rw [D_mul i x (contDiff_apply ℝ (fun _ : Fin d => ℝ) i) hden_inv]
  simp only [D_coord]
  rw [hden_invD, hdenD]
  dsimp [den, denominator, c]
  field_simp [ne_of_gt (denominator_pos i n x)]
  ring

theorem test_bounded (i : Fin d) (n : ℕ) :
    ∃ K : ℝ, ∀ x, |test i n x| ≤ K := by
  let N : ℝ := (n : ℝ) + 1
  refine ⟨N, fun x => ?_⟩
  have hN : 1 ≤ N := by
    dsimp [N]
    nlinarith [show (0:ℝ) ≤ (n:ℝ) from Nat.cast_nonneg n]
  have hden : 0 < denominator i n x := denominator_pos i n x
  have hcoord : |x i| ≤ 1 + (x i)^2 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (x i + 1 / 2), sq_nonneg (x i - 1 / 2)]
  have hid : N * denominator i n x = N + (x i)^2 := by
    dsimp [N, denominator]
    field_simp
  have hnum : |x i| ≤ N * denominator i n x := by
    rw [hid]
    nlinarith
  change |x i / denominator i n x| ≤ N
  rw [abs_div, abs_of_pos hden]
  exact (div_le_iff₀ hden).2 hnum

theorem slope_bounded (i : Fin d) (n : ℕ) (x : Space d) :
    |slopeTest i n x| ≤ 1 := by
  rw [slope_formula]
  let q : ℝ := (1 / ((n : ℝ) + 1)) * (x i)^2
  change |(1-q) / (1+q)^2| ≤ 1
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hnum : |1 - q| ≤ 1 + q := by
    rw [abs_le]
    constructor <;> nlinarith
  have hden : 0 < (1 + q)^2 := by positivity
  have hden_sq : 1 + q ≤ (1 + q)^2 := by nlinarith [sq_nonneg q]
  rw [show |(1 - q) / (1 + q)^2| = |1 - q| / (1 + q)^2 by
    rw [abs_div, abs_of_pos hden]]
  exact (div_le_one hden).2 (hnum.trans hden_sq)

theorem slope_continuous (i : Fin d) (n : ℕ) : Continuous (slopeTest i n) :=
  (smooth_D i (test_smooth i n)).continuous

private theorem test_memLp (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (i : Fin d) (n : ℕ) : MemLp (test i n) 2 μ := by
  obtain ⟨K,hK⟩ := test_bounded i n
  have hK0 : 0 ≤ K := (abs_nonneg (test i n (fun _ => 0))).trans (hK _)
  apply (memLp_two_iff_integrable_sq (test_continuous i n).aestronglyMeasurable).2
  apply (integrable_const (K^2)).mono' ((test_continuous i n).pow 2).aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  change |(test i n x)^2| ≤ K^2
  rw [abs_of_nonneg (sq_nonneg (test i n x))]
  have hsq := (sq_le_sq₀ (abs_nonneg (test i n x)) hK0).2 (hK x)
  simpa only [sq_abs] using hsq

private theorem slope_memLp (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (i : Fin d) (n : ℕ) : MemLp (slopeTest i n) 2 μ := by
  apply (memLp_two_iff_integrable_sq (slope_continuous i n).aestronglyMeasurable).2
  apply (integrable_const (1:ℝ)).mono' ((slope_continuous i n).pow 2).aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  change |(slopeTest i n x)^2| ≤ (1:ℝ)
  rw [abs_of_nonneg (sq_nonneg (slopeTest i n x))]
  have hsq := (sq_le_sq₀ (abs_nonneg (slopeTest i n x)) (by norm_num : 0 ≤ (1:ℝ))).2
    (slope_bounded i n x)
  simpa only [sq_abs, one_pow] using hsq

theorem variational {u : Space d → ℝ} [IsProbabilityMeasure (law u)]
    (h : Prepared u) (i : Fin d) (n : ℕ) (z : ℝ) :
    2*z*(∫ x, slopeTest i n x ∂law u) - z^2*(∫ x, (test i n x)^2 ∂law u) ≤ info u i := by
  have ht : MemLp (test i n) 2 (law u) := test_memLp (law u) i n
  have hs : MemLp (slopeTest i n) 2 (law u) := slope_memLp (law u) i n
  have hone : MemLp (fun _ : Space d => (1:ℝ)) 2 (law u) := by
    apply (memLp_two_iff_integrable_sq ((continuous_const : Continuous (fun _ : Space d => (1:ℝ))).aestronglyMeasurable)).2
    simp
  have hIBP : bracket u (D i u) (test i n) + (∫ x, slopeTest i n x ∂law u) = 0 := by
    have hm := (mean_pair (h.score i) ht).add (mean_pair hs hone)
    have hc := hm.cancelled h.smooth
      (cartesian i h.smooth (test_smooth i n) (ht.integrable (by norm_num)))
      (by
        intro x
        simp only [slopeTest]
        ring)
    simpa [bracket] using hc
  have hmExp : Mean (law u)
      (info u i + 2*z*bracket u (D i u) (test i n) + z^2*energy u (test i n))
      (fun x => (D i u x)^2 + (2*z)*(D i u x*test i n x) + z^2*(test i n x)^2) := by
    exact ((mean_energy (h.score i)).add ((mean_pair (h.score i) ht).scale (2*z))).add
      ((mean_energy ht).scale (z^2))
  have hmSq := mean_energy ((h.score i).add (ht.const_mul z))
  have hvalue := hmExp.eq hmSq (by
    intro x
    change (D i u x)^2 + (2*z)*(D i u x*test i n x) + z^2*(test i n x)^2 =
      (D i u x + z*test i n x)^2
    ring)
  have hnonneg : 0 ≤ energy u (D i u + fun x => z*test i n x) := energy_nonneg _ _
  rw [(mean_energy ht).value]
  have hcross : 2*z*bracket u (D i u) (test i n) +
      2*z*(∫ x, slopeTest i n x ∂law u) = 0 := by
    rw [← mul_add, hIBP, mul_zero]
  linarith only [hvalue, hnonneg, hcross]

end
end Landau.Velocity.Escape
