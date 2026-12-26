module
public import Sharp.VarianceMixture
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {Ω S A D : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace D] {P : Measure Ω}
    {X : Ω → S} {U : Ω → A}

theorem map_left_noise (hx : AEMeasurable X P) (G : Measure D) [IsProbabilityMeasure G] :
    (P.prod G).map (fun p => X p.1) = P.map X := by
  change (P.prod G).map (X ∘ Prod.fst) = _
  rw [← AEMeasurable.map_map_of_aemeasurable _ measurable_fst.aemeasurable,
    Measure.map_fst_prod, measure_univ, one_smul]
  simpa using hx

theorem map_right_noise (hu : AEMeasurable U P) (G : Measure D) [IsProbabilityMeasure G] :
    (P.prod G).map (fun p => (U p.1,p.2)) = (P.map U).prod G := by
  have he := Measure.map_prod_map_of_aemeasurable P G hu aemeasurable_id
  rw [Measure.map_id] at he
  exact he.symm

theorem indep_noise [IsProbabilityMeasure P] (hx : AEMeasurable X P) (hu : AEMeasurable U P)
    (hi : IndepFun X U P) (G : Measure D) [IsProbabilityMeasure G] :
    IndepFun (fun p => X p.1) (fun p => (U p.1,p.2)) (P.prod G) := by
  apply (indepFun_iff_map_prod_eq_prod_map_map
    (show AEMeasurable (fun p => X p.1) (P.prod G) from hx.comp_fst)
    (show AEMeasurable (fun p => (U p.1,p.2)) (P.prod G) from hu.prodMap aemeasurable_id)).mpr
  rw [map_left_noise hx G, map_right_noise hu G, ← Measure.prodAssoc_prod,
    ← hi.map_prod_eq_prod_map_map hx hu, ← map_right_noise (hx.prodMk hu),
    AEMeasurable.map_map_of_aemeasurable MeasurableEquiv.prodAssoc.measurable.aemeasurable
      (show AEMeasurable (fun p => ((X p.1,U p.1),p.2)) (P.prod G) from
        (hx.prodMk hu).prodMap aemeasurable_id)]
  rfl

end
end Landau.Sharp
