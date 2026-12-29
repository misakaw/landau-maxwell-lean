module
public import Sharp.Veil29PosteriorDerivativeBound
@[expose] public section
namespace Landau.Sharp
open Finset
noncomputable section
set_option autoImplicit false

namespace Veil29

/-- Bayes posterior covariance and the square-root density correction combine
into one centered component sum. -/
theorem posterior_root_component_sum
    {ι : Type*} [Fintype ι] (p f fdot T : ι → ℝ) (target : ℝ) :
    (∑ i, p i * fdot i) + (∑ i, p i * (T i * f i)) -
      (∑ i, p i * T i) * ((∑ i, p i * f i) + target) / 2 =
    ∑ i, p i * (fdot i + T i * (f i - ((∑ j, p j * f j) + target) / 2)) := by
  let F := ∑ i, p i * f i
  have hsum : ∑ i, p i * (fdot i + T i * f i - T i * (F + target) / 2) =
      (∑ i, p i * fdot i) + (∑ i, p i * (T i * f i)) -
        (∑ i, p i * T i) * (F + target) / 2 := by
    calc
      _ = ∑ i, (p i * fdot i + p i * (T i * f i) - p i * T i * (F + target) / 2) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = (∑ i, p i * fdot i) + (∑ i, p i * (T i * f i)) -
          ∑ i, p i * T i * (F + target) / 2 := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = _ := by
        have htemp : (∑ i, p i * T i * (F + target) / 2) =
            (∑ i, p i * T i) * (F + target) / 2 := by
          calc
            _ = (∑ i, p i * T i * (F + target)) / 2 := by rw [Finset.sum_div]
            _ = ((∑ i, p i * T i) * (F + target)) / 2 := by rw [Finset.sum_mul]
            _ = _ := by ring
        rw [htemp]
  dsimp [F] at hsum ⊢
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

end Veil29
end
end Landau.Sharp
