module
public import Sharp.Veil29PosteriorAlgebra
public import Sharp.Veil29ScalePath
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity
noncomputable section
set_option autoImplicit false

namespace Veil29

def scaleMixtureDensity {n : ℕ} (weight σ τ : Fin n → ℝ)
    (q : ℝ) (x : Space 1) : ℝ :=
  AngleMix.density weight
    (fun i X => gauss (d := 1) (scalePath σ τ q i ^ 2) X) x

def scaleMixtureScore {n : ℕ} (weight σ τ : Fin n → ℝ)
    (q : ℝ) (x : Space 1) : ℝ :=
  AngleMix.posterior weight
    (fun i X => gauss (d := 1) (scalePath σ τ q i ^ 2) X)
    (fun i X => -(X 0) / scalePath σ τ q i ^ 2) x

theorem scaleMixtureDensity_pos {n : ℕ} (weight σ τ : Fin n → ℝ)
    (q : ℝ) (x : Space 1)
    (hw : ∀ i, 0 ≤ weight i) (hsum : ∑ i, weight i = 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hσ : ∀ i, 0 < σ i) (hτ : ∀ i, 0 < τ i) :
    0 < scaleMixtureDensity weight σ τ q x := by
  have hlabel : ∃ i, 0 < weight i := by
    by_contra hn
    have hnonpos : ∀ i, weight i ≤ 0 := by
      intro i
      by_contra hi
      exact hn ⟨i, lt_of_not_ge hi⟩
    have hle : ∑ i, weight i ≤ 0 := Finset.sum_nonpos fun i hi => hnonpos i
    linarith
  unfold scaleMixtureDensity AngleMix.density
  apply Finset.sum_pos'
  · intro i hi
    exact mul_nonneg (hw i)
      (le_of_lt (gauss_pos x
        (sq_pos_of_pos (scalePath_pos σ τ q i hq0 hq1 (hσ i) (hτ i)))) )
  · obtain ⟨i, hi⟩ := hlabel
    exact ⟨i, Finset.mem_univ i,
      mul_pos hi (gauss_pos x
        (sq_pos_of_pos (scalePath_pos σ τ q i hq0 hq1 (hσ i) (hτ i))))⟩

end Veil29
end
end Landau.Sharp
