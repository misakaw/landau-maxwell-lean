module
public import Sharp.TranslationDefect
public import Sharp.CoordinateAC
public import Landau.FlowDecay
@[expose] public section
namespace Landau.Velocity
open MeasureTheory Set Filter Topology Angular
open scoped ContDiff Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {d : ℕ} {ν : Curve d} {r s a b : ℝ}
  {U : Path d} {M : ℝ → Fin d → ℝ} (i : Fin d)


variable {u : Space d → ℝ}

def rotateIncome (u : Space d → ℝ) (i k l : Fin d) : ℝ :=
  (if i = k then info u l - info u i else 0) +
  (if i = l then info u k - info u i else 0) - planeGradient u k l i

theorem rotate_income_sum (u : Space d → ℝ) :
    half (rotateIncome u i) ≤ ∑ j, info u j - (d:ℝ)*info u i := by
  have h₁ : ∑ k, ∑ l, (if i = k then info u l - info u i else 0) =
      ∑ j, info u j - (d:ℝ)*info u i := by
    rw [Finset.sum_comm]
    simp [Finset.sum_sub_distrib]
  have h₂ : ∑ k, ∑ l, (if i = l then info u k - info u i else 0) =
      ∑ j, info u j - (d:ℝ)*info u i := by
    simp [Finset.sum_sub_distrib]
  have hz : 0 ≤ ∑ k, ∑ l, planeGradient u k l i :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => energy_nonneg _ _
  unfold half rotateIncome
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,h₁,h₂]
  linarith only [hz]

theorem axis_rate_of_rotation [IsProbabilityMeasure (law u)]
    (hd : 2 ≤ d) (h : Regular u) (m : Fin d → ℝ) (hm : ∀ j, 0 ≤ m j)
    (hr : ∀ k l, Mean (law u) (rotateIncome u i k l) (coordinateRotationDefect u i k l)) :
    (∫ x, -Real.exp (u x) * coordinateLocalSource (weights m (order d)) u
      (logRate (weights m (order d)) u) i x)/2 ≤
        info u i + (∑ j, info u j - (d:ℝ)*info u i)/order d - m i * (info u i)^2 := by
  let q := order d
  have hq := order_pos hd
  have ha := mean_energy (h.score i)
  have ht := translation_defect_weighted_mean h i m
  have hh := (mean_half hr).scale (1/q)
  have hs := ((ha.add (ht.add hh)).scale 2).to_volume h.smooth.continuous
  have he (x) :
      -Real.exp (u x) * coordinateLocalSource (weights m q) u
        (logRate (weights m q) u) i x =
      Real.exp (u x) * (2*((D i u x)^2 +
        ((∑ j, m j * coordinateChannelDefect u i (.inl j) x) +
          1/q * half (fun k l => coordinateRotationDefect u i k l x)))) := by
    have hc := coordinate_source_channel_expansion (weights m q) i h.smooth x
    rw [sum_weights] at hc
    rw [neg_mul,← mul_neg]
    congr 1
    unfold coordinateRotationDefect
    linarith only [hc]
  change (∫ x, -Real.exp (u x) * coordinateLocalSource (weights m q) u
    (logRate (weights m q) u) i x)/2 ≤ _
  simp_rw [he]
  rw [hs.value]
  have hb := div_le_div_of_nonneg_right (rotate_income_sum i u) hq.le
  have hw := translation_defect_weighted_bound h i m hm
  unfold info q at *
  rw [one_div,inv_mul_eq_div]
  linarith only [hb,hw]

#print axioms rotate_income_sum
#print axioms axis_rate_of_rotation

end
end Landau.Velocity
