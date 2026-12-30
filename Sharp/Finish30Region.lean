module
public import Sharp.Finish30Box
public import Sharp.Lagoon30Resolve
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Closure
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open BeamModel (beta)
open Vista (Strip clock damp normFactor)
open Crate (radius)
variable {q : ℕ} {T t δ v j ξ : ℝ}

open Basin (z c0)
open Rill (frame)
open Delta (At)
open Ledger (quoteAt)

open Facet (pZ pC)
variable {E F : ℝ → ℝ}

theorem scalar (h : Lagoon.System j E F) (hj : j ∈ Icc (0:ℝ) (1/3))
    (ht : t ∈ Ioc (0:ℝ) (103/1000))
    (he : ∀ s, 0 < s → E s = s*(z j s-pZ j s))
    (hf : ∀ s, 0 < s → F s = s^2*(c0 j s-pC j s)) :
    At j (z j) (c0 j) t := by
  have he' := h.diffE t (Ioc_subset_Icc_self ht)
  have hf' := h.diffF t (Ioc_subset_Icc_self ht)
  have hp : DifferentiableAt ℝ (pZ j) t := by unfold pZ; fun_prop
  have hq : DifferentiableAt ℝ (pC j) t := by unfold pC; fun_prop
  have hz : DifferentiableAt ℝ (z j) t := by
    have hh : DifferentiableAt ℝ (fun s => E s/s + pZ j s) t :=
      (he'.div differentiableAt_id ht.1.ne').add hp
    refine hh.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht.1] with s hs
    have hs0 : 0 < s := hs
    rw [he s hs0,mul_div_cancel_left₀ _ hs0.ne',sub_add_cancel]
  have hc : DifferentiableAt ℝ (c0 j) t := by
    have hh : DifferentiableAt ℝ (fun s => F s/s^2 + pC j s) t :=
      (hf'.div (differentiableAt_id.pow 2) (pow_ne_zero _ ht.1.ne')).add hq
    refine hh.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht.1] with s hs
    have hs0 : 0 < s := hs
    rw [hf s hs0,mul_div_cancel_left₀ _ (pow_ne_zero _ hs0.ne'),sub_add_cancel]
  exact ⟨hz,hc,Lagoon.normalize h hj ht hz hc he hf⟩

#print axioms scalar

end Closure
end
end Landau.Sharp
