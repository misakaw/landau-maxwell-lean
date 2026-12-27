module
public import Sharp.TagFields

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {d : ℕ} {u : Space d → ℝ} {i : Fin d} {B : ℝ}

def scoreCut (i : Fin d) (n : ℕ) (u : Space d → ℝ) : Space d → ℝ :=
  fun x => cut n x * (-D i u x)

theorem scoreCut_smooth (hu : ContDiff ℝ ∞ u) (i : Fin d) (n : ℕ) :
    ContDiff ℝ ∞ (scoreCut i n u) := by
  unfold scoreCut
  fun_prop

theorem scoreCut_compact (i : Fin d) (n : ℕ) : HasCompactSupport (scoreCut i n u) := by
  unfold scoreCut
  exact (cut_compact n).mul_right (f' := fun x => -D i u x)

theorem scoreCut_memLp (h : Prepared u) [IsProbabilityMeasure (law u)]
    (i : Fin d) (n : ℕ) : MemLp (scoreCut i n u) 2 (law u) := by
  have hsquare : Integrable (fun x => (D i u x)^2) (law u) :=
    (memLp_two_iff_integrable_sq (h.score i).aestronglyMeasurable).mp (h.score i)
  have hcut2 : Integrable (fun x => (cut n x)^2*(D i u x)^2) (law u) := by
    have hh := hsquare.bdd_mul ((smooth_cut n).pow 2).continuous.aestronglyMeasurable
      (c := 1) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (cut n x))]
        have hc : 0 ≤ cut n x := bump.nonneg
        have hc' : cut n x ≤ 1 := bump.le_one
        nlinarith [mul_nonneg hc (sub_nonneg.mpr hc')])
    exact hh.congr (ae_of_all _ fun x => by ring)
  apply (memLp_two_iff_integrable_sq
    ((scoreCut_smooth h.smooth i n).continuous.aestronglyMeasurable)).mpr
  exact hcut2.congr (ae_of_all _ fun x => by simp [scoreCut]; ring)

theorem scoreCut_integrable_D (h : Prepared u) [IsProbabilityMeasure (law u)]
    (i : Fin d) (n : ℕ) : Integrable (D i (scoreCut i n u)) (law u) := by
  exact (smooth_D i (scoreCut_smooth h.smooth i n)).continuous.integrable_of_hasCompactSupport
    ((scoreCut_compact (u := u) i n).fderiv_apply ℝ (e i))

theorem scoreCut_ibp (h : Prepared u) [IsProbabilityMeasure (law u)]
    (i : Fin d) (n : ℕ) :
    (∫ x, D i (scoreCut i n u) x ∂law u) =
      ∫ x, cut n x * (D i u x)^2 ∂law u := by
  let hf := scoreCut_smooth h.smooth i n
  have ht := (tagFields_of_prepared h).test (MeasurePreserving.id (law u))
    (.inl i) hf (scoreCut_memLp h i n) (scoreCut_integrable_D h i n)
  calc
    (∫ x, D i (scoreCut i n u) x ∂law u) =
        pairing (law u) (D i (scoreCut i n u)) := rfl
    _ = ∫ x, scoreCut i n u x * tagScore (fun y => y) u (.inl i) x ∂law u :=
      ht.value.symm
    _ = ∫ x, cut n x * (D i u x)^2 ∂law u := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        simp [scoreCut, tagScore, X, direction, Direction.act]
        ring

theorem compact_score_test_bound [IsProbabilityMeasure (law u)]
    (h : Prepared u) (i : Fin d) (B : ℝ)
    (htest : ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, 2 * D i φ x - φ x ^ 2 ∂law u) ≤ B) :
    info u i ≤ B := by
  have hscore := h.score i
  have hsquare : Integrable (fun x => (D i u x)^2) (law u) :=
    (memLp_two_iff_integrable_sq hscore.aestronglyMeasurable).mp hscore
  let a (n : ℕ) (x : Space d) := (2*cut n x-(cut n x)^2)*(D i u x)^2
  have hdom (n : ℕ) (x : Space d) : ‖a n x‖ ≤ (D i u x)^2 := by
    have hc : 0 ≤ cut n x := bump.nonneg
    have hc' : cut n x ≤ 1 := bump.le_one
    have ha : 0 ≤ 2*cut n x-(cut n x)^2 := by nlinarith
    have ha' : 2*cut n x-(cut n x)^2 ≤ 1 := by nlinarith
    change ‖(2*cut n x-(cut n x)^2)*(D i u x)^2‖ ≤ (D i u x)^2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha (sq_nonneg _))]
    nlinarith [mul_le_mul_of_nonneg_right ha' (sq_nonneg (D i u x))]
  have hpoint (x : Space d) : Tendsto (fun n => a n x) atTop (𝓝 ((D i u x)^2)) := by
    have hc := cut_limit x
    have hcont : Continuous (fun c : ℝ => (2*c-c^2)*(D i u x)^2) := by fun_prop
    have hh := hcont.continuousAt.tendsto.comp hc
    change Tendsto (fun n => (2*cut n x-(cut n x)^2)*(D i u x)^2) atTop
      (𝓝 ((D i u x)^2))
    convert hh using 1 <;> norm_num [Function.comp_def]
  have hcont_a (n : ℕ) : Continuous (a n) := by
    unfold a
    have hD : Continuous (fun x => D i u x) := (smooth_D i h.smooth).continuous
    have hcut : Continuous (cut n) := (smooth_cut (d := d) n).continuous
    exact ((continuous_const.mul hcut).sub (hcut.pow 2)).mul (hD.pow 2)
  have hlim : Tendsto (fun n => ∫ x, a n x ∂law u) atTop
      (𝓝 (∫ x, (D i u x)^2 ∂law u)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => (D i u x)^2)
      (fun n => (hcont_a n).aestronglyMeasurable) hsquare ?_ ?_
    · intro n
      exact ae_of_all _ (hdom n)
    · exact ae_of_all _ hpoint
  have hbound (n : ℕ) : (∫ x, a n x ∂law u) ≤ B := by
    have hφ := htest (scoreCut i n u) (scoreCut_smooth h.smooth i n)
      (scoreCut_compact i n)
    have hder := scoreCut_integrable_D h i n
    have hφsq : Integrable (fun x => (scoreCut i n u x)^2) (law u) :=
      (memLp_two_iff_integrable_sq (scoreCut_memLp h i n).aestronglyMeasurable).mp
        (scoreCut_memLp h i n)
    have h2der : Integrable (fun x => 2*D i (scoreCut i n u) x) (law u) := by
      simpa [mul_comm] using hder.const_mul 2
    have hcutI : Integrable (fun x => cut n x * (D i u x)^2) (law u) := by
      have hh := hsquare.bdd_mul (smooth_cut n).continuous.aestronglyMeasurable (c := 1)
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ cut n x from bump.nonneg)]
          exact bump.le_one)
      exact hh.congr (ae_of_all _ fun x => by ring)
    have hcut2I : Integrable (fun x => (cut n x)^2 * (D i u x)^2) (law u) := by
      have hh := hsquare.bdd_mul ((smooth_cut n).pow 2).continuous.aestronglyMeasurable
        (c := 1) (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (cut n x))]
          have hc : 0 ≤ cut n x := bump.nonneg
          have hc' : cut n x ≤ 1 := bump.le_one
          nlinarith [mul_nonneg hc (sub_nonneg.mpr hc')])
      exact hh.congr (ae_of_all _ fun x => by ring)
    have hA : Integrable (fun x => 2*(cut n x*(D i u x)^2)) (law u) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hcutI.const_mul 2
    have hiden :
        (∫ x, 2*D i (scoreCut i n u) x-(scoreCut i n u x)^2 ∂law u) =
          ∫ x, a n x ∂law u := by
      calc
        _ = 2*(∫ x, cut n x*(D i u x)^2 ∂law u) -
              ∫ x, (scoreCut i n u x)^2 ∂law u := by
          rw [integral_sub h2der hφsq, integral_const_mul, scoreCut_ibp h i n]
        _ = 2*(∫ x, cut n x*(D i u x)^2 ∂law u) -
              ∫ x, (cut n x)^2*(D i u x)^2 ∂law u := by
          congr 1
          apply integral_congr_ae
          exact ae_of_all _ fun x => by simp [scoreCut]; ring
        _ = ∫ x, 2*(cut n x*(D i u x)^2)-(cut n x)^2*(D i u x)^2 ∂law u := by
          symm
          rw [integral_sub hA hcut2I, integral_const_mul]
        _ = ∫ x, a n x ∂law u := by
          apply integral_congr_ae
          exact ae_of_all _ fun x => by simp [a]; ring
    rw [← hiden]
    exact hφ
  have hlim_le : (∫ x, (D i u x)^2 ∂law u) ≤ B := by
    apply le_of_tendsto hlim
    exact Filter.Eventually.of_forall hbound
  simpa only [info, energy_eq] using hlim_le

#print axioms compact_score_test_bound

end
end Landau.Sharp
