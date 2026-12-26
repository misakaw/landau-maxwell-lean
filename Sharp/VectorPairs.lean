module
public import Sharp.BrownianEnergy
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000


variable {Ω ι A D : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace D]
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → A} {Y : ι → Ω → D}

theorem independent_arrays (hx : ∀ i, AEMeasurable (X i) P)
    (hy : ∀ i, AEMeasurable (Y i) P)
    (h : iIndepFun (fun i ω => (X i ω,Y i ω)) P)
    (hi : ∀ i, IndepFun (X i) (Y i) P) :
    IndepFun (fun ω i => X i ω) (fun ω i => Y i ω) P := by
  have hx' : iIndepFun X P := h.comp (fun _ => Prod.fst) (fun _ => measurable_fst)
  have hy' : iIndepFun Y P := h.comp (fun _ => Prod.snd) (fun _ => measurable_snd)
  have hp := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hx i).prodMk (hy i))).mp h
  have hf (i : ι) := (hi i).map_prod_eq_prod_map_map (hx i) (hy i)
  simp_rw [hf] at hp
  have mX : AEMeasurable (fun ω i => X i ω) P := .of_eval hx
  have mY : AEMeasurable (fun ω i => Y i ω) P := .of_eval hy
  have mZ : AEMeasurable (fun ω i => (X i ω,Y i ω)) P :=
    .of_eval fun i => (hx i).prodMk (hy i)
  apply (indepFun_iff_map_prod_eq_prod_map_map mX mY).mpr
  rw [(iIndepFun_iff_map_fun_eq_pi_map hx).mp hx', (iIndepFun_iff_map_fun_eq_pi_map hy).mp hy']
  let e := MeasurableEquiv.arrowProdEquivProdArrow A D ι
  have hm := measurePreserving_arrowProdEquivProdArrow A D ι
    (fun i => P.map (X i)) (fun i => P.map (Y i))
  rw [← hm.map_eq, ← hp, AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
    mZ]
  rfl

end
end Landau.Sharp
