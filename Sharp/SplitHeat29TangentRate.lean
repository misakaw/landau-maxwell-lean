module
public import Sharp.SplitHeat29TangentCost
public import Sharp.SplitHeat29TangentScatter
public import Sharp.SplitHeat29TangentFees
public import Sharp.SplitHeat29TangentDrift
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Tangent
open Turn Two Landau.Velocity.Walk BeamModel
variable {i j k : Fin d} {T δ : ℝ} {G : Profile} {p : Space d}

theorem inc_eq (hd : 2 ≤ d) (T δ s : ℝ) :
    costInc d T δ s+2*(forceH d T s*Yh d s+order d*(forceC d T s*Yc d s))+
      fee1 d T δ s+turns d T δ s =
      slopeBill d T s+excess d T δ s := by
  have hq := order_pos hd
  have ht := thermalFactor_pos d s
  unfold costInc forceH forceC fee1 slopeBill excess coldExcess hotCost coldLin beta
  field_simp
  ring

theorem due_le (hd : 2 ≤ d) (hm : Standard μ) (k : Fin d)
    (hδ : diffusivity μ k ≤ 1/2) (hs : s ∈ Ioc 0 T) :
    Orbit.due (gauge T (diffusivity μ k)) (scheme μ k T) μ k s
        (chordInfo μ 0 ((d:ℝ)/order d) s) ≤
      baseline d T s + diffusivity μ k*(slopeBill d T s+excess d T (diffusivity μ k) s) := by
  have hf : (scheme μ k T).q s = axis k (forceH d T s) (forceC d T s) :=
    scheme_force hd _ _ _ _
  have hx : (scheme μ k T).u s = Orbit.clock.u s := rfl
  have hc : (scheme μ k T).c s = Orbit.clock.c s := rfl
  have hm' : (scheme μ k T).M s = prescribed μ s := rfl
  have hl : (scheme μ k T).L = star k := rfl
  have hk : (gauge T (diffusivity μ k)).κ = 1/2 := rfl
  rw [Orbit.due,Orbit.billAt,Orbit.turnAt,bill]
  change cost _ _ _ _ _ _ _ + 2*(scheme μ k T).u s*driftBill _ ((scheme μ k T).q s) _ +
    _ + _ ≤ _
  rw [scheme_weights,hf,hx,hc,hm',hl,hk,drift_eq hd hm,charge_eq hd,fee_eq hd hm,
    label_dot hd hm,← inc_eq hd]
  linarith only [baseline_eq hd hs.1 T,cost_le hd hm k hδ hs,scatter_le hd hm k hs,
    drift_charge d T (diffusivity μ k) s]

#print axioms due_le

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
