module
public import Sharp.VarianceMixture
public import Mathlib.Probability.Kernel.CondDistrib
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {Ω S A : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace A]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure A} [IsProbabilityMeasure ν]
    {X : Ω → S} {U : Ω → A} {F : S × A → ℝ}

def pushChannel (ν : Measure A) (F : S × A → ℝ) : Kernel S ℝ :=
  (Kernel.id ×ₖ Kernel.const S ν).map F

theorem pushChannel_at (hf : Measurable F) (w : S) :
    pushChannel ν F w = ν.map (fun a => F (w,a)) := by
  ext s hs
  rw [pushChannel, Kernel.map_apply _ hf, Measure.map_apply hf hs,
    Kernel.id_prod_apply' _ _ (hf hs), Kernel.const_apply,
    Measure.map_apply (show Measurable (fun a => F (w,a)) from hf.comp measurable_prodMk_left) hs]
  rfl

theorem pushChannel_joint (hf : Measurable F) (μ : Measure S) [IsProbabilityMeasure μ] :
    (μ.prod ν).map (fun p => (p.1, F p)) = μ ⊗ₘ pushChannel ν F := by
  have : IsMarkovKernel (pushChannel ν F) := by
    unfold pushChannel
    exact Kernel.IsMarkovKernel.map _ hf
  ext s hs
  rw [Measure.map_apply (measurable_fst.prodMk hf) hs, Measure.compProd_apply hs,
    Measure.prod_apply ((measurable_fst.prodMk hf) hs)]
  apply lintegral_congr
  intro w
  rw [pushChannel_at hf, Measure.map_apply (show Measurable (fun a => F (w,a)) from hf.comp measurable_prodMk_left)
    (measurable_prodMk_left hs)]
  rfl

theorem cond_channel (hx : AEMeasurable X P) (hu : AEMeasurable U P)
    (hi : IndepFun X U P) (hf : Measurable F) {Y : Ω → ℝ}
    (hy : (fun ω => F (X ω,U ω)) =ᵐ[P] Y) :
    condDistrib Y X P =ᵐ[P.map X] (fun w => (P.map U).map (fun a => F (w,a))) := by
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hx).mpr inferInstance
  have : IsProbabilityMeasure (P.map U) := (Measure.isProbabilityMeasure_map_iff hu).mpr inferInstance
  have : IsMarkovKernel (pushChannel (P.map U) F) := by
    unfold pushChannel
    exact Kernel.IsMarkovKernel.map _ hf
  have hym : AEMeasurable Y P := (hf.comp_aemeasurable (hx.prodMk hu)).congr hy
  have hk : P.map (fun ω => (X ω,Y ω)) = P.map X ⊗ₘ pushChannel (P.map U) F := by
    rw [← pushChannel_joint hf, ← hi.map_prod_eq_prod_map_map hx hu,
      AEMeasurable.map_map_of_aemeasurable (measurable_fst.prodMk hf).aemeasurable (hx.prodMk hu)]
    apply Measure.map_congr
    filter_upwards [hy] with ω hω
    exact Prod.ext rfl hω.symm
  exact (condDistrib_ae_eq_of_measure_eq_compProd hx hym hk).trans
    (ae_of_all _ (fun w => pushChannel_at hf w))

end
end Landau.Sharp
