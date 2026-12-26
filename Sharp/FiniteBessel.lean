module
public import Sharp.TimeQuadrature
@[expose] public section
namespace Landau.Sharp
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem finite_bessel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : ι → ℝ → ℝ}
    (hu : ∀ i, Continuous (U i))
    (ho : ∀ i j, (∫ t in (0:ℝ)..1, U i t * U j t) = if i=j then 1 else 0)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∑ i, (∫ t in (0:ℝ)..1, U i t * f t)^2) ≤
      ∫ t in (0:ℝ)..1, f t ^ 2 := by
  classical
  let coeff : ι → ℝ := fun i => ∫ t in (0:ℝ)..1, U i t * f t
  let proj : ℝ → ℝ := fun t => ∑ i, coeff i * U i t
  have hcont_sum (F : ι → ℝ → ℝ) (hF : ∀ i, Continuous (F i)) :
      ∀ s : Finset ι, Continuous (fun t => ∑ i ∈ s, F i t) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (continuous_const : Continuous fun _ : ℝ => (0:ℝ))
    | @insert i s hi ih =>
      convert (hF i).add ih using 1
      ext t
      simp [Finset.sum_insert, hi]
  have hsum (F : ι → ℝ → ℝ) (hF : ∀ i, Continuous (F i)) (k : ℝ → ℝ)
      (hk : Continuous k) :
      (∫ t in (0:ℝ)..1, (∑ i, F i t) * k t) =
        ∑ i, ∫ t in (0:ℝ)..1, F i t * k t := by
    have hsum' (s : Finset ι) :
        (∫ t in (0:ℝ)..1, (∑ i ∈ s, F i t) * k t) =
          ∑ i ∈ s, ∫ t in (0:ℝ)..1, F i t * k t := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        have hfirst : IntervalIntegrable (fun t => F i t * k t) volume 0 1 :=
          ((hF i).mul hk).intervalIntegrable 0 1
        have hrest : IntervalIntegrable
            (fun t => (∑ j ∈ s, F j t) * k t) volume 0 1 :=
          ((hcont_sum F hF s).mul hk).intervalIntegrable 0 1
        calc
          _ = ∫ t in (0:ℝ)..1, F i t * k t + (∑ j ∈ s, F j t) * k t := by
            apply intervalIntegral.integral_congr
            intro t ht
            ring
          _ = (∫ t in (0:ℝ)..1, F i t * k t) +
              (∫ t in (0:ℝ)..1, (∑ j ∈ s, F j t) * k t) :=
            intervalIntegral.integral_add hfirst hrest
          _ = _ := by rw [ih]
    simpa using hsum' Finset.univ
  have hlin (k : ℝ → ℝ) (hk : Continuous k) :
      (∫ t in (0:ℝ)..1, proj t * k t) =
        ∑ i, coeff i * (∫ t in (0:ℝ)..1, U i t * k t) := by
    rw [show (∫ t in (0:ℝ)..1, proj t * k t) =
      ∫ t in (0:ℝ)..1, (∑ i, coeff i * U i t) * k t by rfl]
    rw [hsum (fun i t => coeff i * U i t) (fun i => (continuous_const.mul (hu i))) k hk]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    ring
  have hgf : (∫ t in (0:ℝ)..1, proj t * f t) = ∑ i, coeff i ^ 2 := by
    rw [hlin f hf]
    apply Finset.sum_congr rfl
    intro i hi
    change coeff i * coeff i = coeff i ^ 2
    ring
  have hgu (j : ι) :
      (∫ t in (0:ℝ)..1, proj t * U j t) = coeff j := by
    rw [hlin (U j) (hu j)]
    calc
      _ = ∑ i, coeff i * (if i = j then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← ho i j]
      _ = coeff j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i hi hne
          simp [hne]
        · intro hj
          exact (hj (Finset.mem_univ j)).elim
  have hgg : (∫ t in (0:ℝ)..1, proj t * proj t) = ∑ i, coeff i ^ 2 := by
    rw [hlin proj (by fun_prop)]
    have hUi (i : ι) : (∫ t in (0:ℝ)..1, U i t * proj t) = coeff i := by
      calc
        _ = ∫ t in (0:ℝ)..1, proj t * U i t := by
          apply intervalIntegral.integral_congr
          intro t ht
          ring
        _ = coeff i := hgu i
    simp_rw [hUi]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hnonneg : 0 ≤ ∫ t in (0:ℝ)..1, (f t - proj t)^2 :=
    intervalIntegral.integral_nonneg zero_le_one (fun t ht => sq_nonneg _)
  have hidentity :
      (∫ t in (0:ℝ)..1, (f t - proj t)^2) =
        (∫ t in (0:ℝ)..1, f t^2) - ∑ i, coeff i^2 := by
    have hpoint (t : ℝ) : (f t - proj t)^2 = f t^2 - 2 * (proj t * f t) + proj t^2 := by ring
    calc
      _ = ∫ t in (0:ℝ)..1, f t^2 - 2 * (proj t * f t) + proj t^2 := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact hpoint t
      _ = (∫ t in (0:ℝ)..1, f t^2) -
          2 * (∫ t in (0:ℝ)..1, proj t * f t) +
          (∫ t in (0:ℝ)..1, proj t * proj t) := by
        have hcross : Continuous (fun t => proj t * f t) := by fun_prop
        have hproj_sq : Continuous (fun t => proj t ^ 2) := by fun_prop
        have hleft : IntervalIntegrable (fun t => f t^2 - 2 * (proj t * f t)) volume 0 1 :=
          (hf.pow 2).sub (continuous_const.mul hcross) |>.intervalIntegrable 0 1
        have hright : IntervalIntegrable (fun t => proj t ^ 2) volume 0 1 :=
          hproj_sq.intervalIntegrable 0 1
        calc
          _ = (∫ t in (0:ℝ)..1, f t^2 - 2 * (proj t * f t)) +
              (∫ t in (0:ℝ)..1, proj t ^ 2) :=
            intervalIntegral.integral_add hleft hright
          _ = ((∫ t in (0:ℝ)..1, f t^2) -
              ∫ t in (0:ℝ)..1, 2 * (proj t * f t)) +
              (∫ t in (0:ℝ)..1, proj t ^ 2) := by
            congr 1
            exact intervalIntegral.integral_sub ((hf.pow 2).intervalIntegrable 0 1)
              ((continuous_const.mul hcross).intervalIntegrable 0 1)
          _ = ((∫ t in (0:ℝ)..1, f t^2) -
              2 * (∫ t in (0:ℝ)..1, proj t * f t)) +
              (∫ t in (0:ℝ)..1, proj t ^ 2) := by
            rw [intervalIntegral.integral_const_mul]
          _ = _ := by
            congr 1
            apply intervalIntegral.integral_congr
            intro t ht
            ring
      _ = (∫ t in (0:ℝ)..1, f t^2) - ∑ i, coeff i^2 := by rw [hgf, hgg]; ring
  have hsum_coeff : (∑ i, coeff i ^ 2) =
      ∑ i, (∫ t in (0:ℝ)..1, U i t * f t)^2 := by rfl
  rw [hsum_coeff]
  linarith [hidentity, hnonneg]

end
end Landau.Sharp
