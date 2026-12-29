module
public import Sharp.TriGauss28PosteriorMixedCauchy
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.style.haveILetI false

namespace TriGauss

/-- Finite-mixture integral Cauchy for any finite label type. The `Fin n`
theorem remains the implementation; this wrapper only reindexes labels. -/
theorem finite_label_integral_cauchy {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (D F G : ι → Point → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hD : ∀ i X, 0 ≤ D i X)
    (hDcont : ∀ i, Continuous (D i))
    (hFcont : ∀ i, Continuous (F i)) (hGcont : ∀ i, Continuous (G i))
    (hF2 : ∀ i, Integrable (fun X : Point => D i X*(F i X)^2) volume)
    (hG2 : ∀ i, Integrable (fun X : Point => D i X*(G i X)^2) volume) :
    (∑ i, w i*(∫ X : Point, D i X*F i X*G i X))^2 ≤
      (∑ i, w i*(∫ X : Point, D i X*(F i X)^2)) *
        (∑ i, w i*(∫ X : Point, D i X*(G i X)^2)) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let w' : Fin (Fintype.card ι) → ℝ := fun k => w (e k)
  let D' : Fin (Fintype.card ι) → Point → ℝ := fun k => D (e k)
  let F' : Fin (Fintype.card ι) → Point → ℝ := fun k => F (e k)
  let G' : Fin (Fintype.card ι) → Point → ℝ := fun k => G (e k)
  have hmain := finite_mixture_integral_cauchy w' D' F' G'
    (fun k => hw (e k)) (fun k X => hD (e k) X)
    (fun k => hDcont (e k)) (fun k => hFcont (e k)) (fun k => hGcont (e k))
    (fun k => hF2 (e k)) (fun k => hG2 (e k))
  have hcross : (∑ i, w i*(∫ X : Point, D i X*F i X*G i X)) =
      ∑ k, w' k*(∫ X : Point, D' k X*F' k X*G' k X) := by
    dsimp [w', D', F', G']
    exact (e.sum_comp (fun i => w i*(∫ X : Point, D i X*F i X*G i X))).symm
  have hleft : (∑ i, w i*(∫ X : Point, D i X*(F i X)^2)) =
      ∑ k, w' k*(∫ X : Point, D' k X*(F' k X)^2) := by
    dsimp [w', D', F']
    exact (e.sum_comp (fun i => w i*(∫ X : Point, D i X*(F i X)^2))).symm
  have hright : (∑ i, w i*(∫ X : Point, D i X*(G i X)^2)) =
      ∑ k, w' k*(∫ X : Point, D' k X*(G' k X)^2) := by
    dsimp [w', D', G']
    exact (e.sum_comp (fun i => w i*(∫ X : Point, D i X*(G i X)^2))).symm
  rw [hcross, hleft, hright]
  exact hmain

end TriGauss
end
end Landau.Sharp
