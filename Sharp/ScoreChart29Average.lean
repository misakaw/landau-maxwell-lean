module
public import Sharp.ScoreChart29Slice
public import Sharp.AlignOrthogonal28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace ScoreChart
variable {d : ℕ}

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open ShadowLaw (unscale coldScale hotScale coldScale_pos hotScale_pos input)
open Tangent (side)
open scoped Matrix BigOperators NNReal
variable {q : ℕ} {k i : Fin (q+1)} {x v y : Space (q+1)}
  {z w : Space q} {a b c l s t : ℝ}
open ProbabilityTheory
variable {m : ℝ≥0} {σ : ℝ → ℝ → Measure ℝ}
    {F : Space q × ℝ → ℝ} {G : Space q → ℝ}
variable {J : Space q ≃L[ℝ] Space q} {p : ℝ → ℝ → ℝ → ℝ} {L K : ℝ}

theorem gaussian_turn (hj : Align.Orthogonal J) (hg : Integrable G (gaussian q)) :
    Integrable (fun w => G (J w)) (gaussian q) ∧
      (∫ w, G (J w) ∂gaussian q) = ∫ w, G w ∂gaussian q := by
  let H := fun w => gauss 2 w*G w
  have hi : Integrable H := (gaussian_eq G).1.mp hg
  have he : (fun w => gauss 2 w*G (J w)) = H ∘ J := by
    funext w
    simp only [H,Function.comp_apply,gauss,hj.norm]
  have hm : MeasurePreserving J.toHomeomorph.toMeasurableEquiv volume volume := hj.unit_volume
  rw [(gaussian_eq _).1,(gaussian_eq _).2,(gaussian_eq G).2,he]
  exact ⟨hj.unit_volume.integrable_comp_of_integrable hi,hm.integral_comp' H⟩

theorem average (hj : Align.Orthogonal J) (hp : BridgeDensities p L K)
    (hi : Integrable F (joint p z)) (hg : Integrable G (gaussian q))
    (h : ∀ w, slice p z F w ≤ G (J w)) :
    (∫ y, F y ∂joint p z) ≤ ∫ w, G w ∂gaussian q := by
  obtain ⟨ha,he⟩ := vertical hp hi
  obtain ⟨hb,hf⟩ := gaussian_turn hj hg
  exact he.le.trans ((integral_mono ha hb h).trans hf.le)

theorem transfer {X U Y : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace Y]
    {π : Measure X} {μ : Measure U} {ν : Measure Y} {f : U → ℝ} {g : Y → ℝ}
    {A : X → U} {B : X → Y} (ha : MeasurePreserving A π μ) (hb : MeasurePreserving B π ν)
    (hf : Integrable f μ) (hg : Measurable g) (he : ∀ x, f (A x) = g (B x)) :
    Integrable g ν ∧ (∫ u, f u ∂μ) = ∫ y, g y ∂ν := by
  have hn : g ∘ B = f ∘ A := funext fun x => (he x).symm
  have hi : Integrable g ν := by
    rw [← hb.map_eq,integrable_map_measure hg.aestronglyMeasurable hb.measurable.aemeasurable,hn]
    exact ha.integrable_comp_of_integrable hf
  refine ⟨hi,?_⟩
  have hm := hf.aestronglyMeasurable
  rw [← ha.map_eq] at hm ⊢
  rw [← hb.map_eq,integral_map ha.measurable.aemeasurable hm,
    integral_map hb.measurable.aemeasurable hg.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ he)

#print axioms average
#print axioms transfer

end ScoreChart
end
end Landau.Sharp
