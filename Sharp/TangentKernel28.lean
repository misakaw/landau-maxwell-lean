module
public import Sharp.TangentFunctional28
public import Sharp.ConditionalChannel
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Tangent

open ProbabilityTheory Landau.Velocity.Atom
open scoped NNReal

variable {q : ℕ} {j : Fin (q+1)} {v x : Space (q+1)} {c θ : ℝ}


variable {Ω S A Z : Type} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P] {G : Measure ℝ}
    [IsProbabilityMeasure G] {X : Ω → S} {U : Ω → A} {F : S × A → ℝ} {L : S × ℝ → ℝ}

theorem independent_channel (hx : Measurable X) (hu : Measurable U)
    (hi : IndepFun X U P) (hf : Measurable F) (hl : Measurable L)
    (he : ∀ y, P.map (fun w => F (y,U w)) = G.map (fun r => L (y,r))) :
    P.map (fun w => (X w,F (X w,U w))) =
      (P.prod G).map (fun p => (X p.1,L (X p.1,p.2))) := by
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map U) := (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).mpr inferInstance
  have hK : pushChannel (P.map U) F = pushChannel G L := by
    ext y : 1
    rw [pushChannel_at hf,pushChannel_at hl,Measure.map_map (show Measurable (fun a => F (y,a)) from hf.comp measurable_prodMk_left) hu]
    exact he y
  have hp : (P.prod G).map (fun p => (X p.1,p.2)) = (P.map X).prod G := by
    simpa only [Measure.map_id,Prod.map_def,id_eq] using
      (Measure.map_prod_map_of_aemeasurable P G hx.aemeasurable aemeasurable_id).symm
  calc
    _ = (P.map (fun w => (X w,U w))).map (fun p => (p.1,F p)) :=
      (Measure.map_map (measurable_fst.prodMk hf) (hx.prodMk hu)).symm
    _ = ((P.prod G).map (fun p => (X p.1,p.2))).map (fun p => (p.1,L p)) := by
      rw [hi.map_prod_eq_prod_map_map hx.aemeasurable hu.aemeasurable,hp,
        pushChannel_joint hf,pushChannel_joint hl,hK]
    _ = _ := Measure.map_map (measurable_fst.prodMk hl) ((hx.comp measurable_fst).prodMk measurable_snd)

theorem independent_output {e : S → Z} (h₀ : Measurable e)
    (hx : Measurable X) (hu : Measurable U)
    (hi : IndepFun X U P) (hf : Measurable F) (hl : Measurable L)
    (he : ∀ y, P.map (fun w => F (y,U w)) = G.map (fun r => L (y,r))) :
    P.map (fun w => (e (X w),F (X w,U w))) =
      (P.prod G).map (fun p => (e (X p.1),L (X p.1,p.2))) := by
  have hh : Measurable (fun p : S × ℝ => (e p.1,p.2)) :=
    (h₀.comp measurable_fst).prodMk measurable_snd
  have h := congrArg (fun μ => Measure.map (fun p : S × ℝ => (e p.1,p.2)) μ)
    (independent_channel hx hu hi hf hl he)
  rw [Measure.map_map hh (show Measurable (fun w => (X w,F (X w,U w)))
    from hx.prodMk (hf.comp (hx.prodMk hu))),
    Measure.map_map hh (show Measurable (fun p : Ω × ℝ => (X p.1,L (X p.1,p.2))) from
      (hx.comp measurable_fst).prodMk
      (hl.comp ((hx.comp measurable_fst).prodMk measurable_snd)))] at h
  exact h

end Tangent

end
end Landau.Sharp
