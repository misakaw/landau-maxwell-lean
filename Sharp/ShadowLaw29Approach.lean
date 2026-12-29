module
public import Sharp.ShadowLaw29Skeleton
public import Sharp.Draw29Converge
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace ShadowLaw
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Tangent (base side)
open scoped Matrix BigOperators
variable {q : ℕ} {k i j : Fin (q+1)} {n N : ℕ}
    {r s t b l h θ : ℝ} {x u z v : Space (q+1)}
open Landau.Sharp.Tangent (left proc localStep)
variable {g : Grid 1} {H : ℕ → Grid 1}
open Increment (drivers pack State)
variable (E : Experiment (q+1))

theorem left_tends (he : E.ContinuousPaths) (hq : 0 < q) (hh : March.Fine H)
    (k : Fin (q+1)) (c : ℝ) (v : Space (q+1)) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    ∃ ψ : ℕ → ℕ, Tendsto ψ atTop atTop ∧ ∀ᵐ w ∂E.P,
      Tendsto (fun j => left E k c v (times (H (φ (ψ j)))) (H (φ (ψ j))).size w)
        atTop (𝓝 (proc E k c v 1 w)) := by
  have h : TendstoInMeasure E.P (fun j w =>
      left E k c v (times (H (φ j))) (H (φ j)).size w k)
        atTop (fun w => proc E k c v 1 w k) :=
    fun ε hε => (axial_limit E he hh k c v ε hε).comp hφ
  obtain ⟨ψ,hψ,ha⟩ := h.exists_seq_tendsto_ae
  refine ⟨ψ,hψ.tendsto_atTop,?_⟩
  have hc : ∀ᵐ w ∂E.P, ∀ j, side k (proc E k c v 1 w) =
      side k (left E k c v (times (H j)) (H j).size w) := by
    refine ae_all_iff.mpr fun j => ?_
    simpa only [(H j).last] using side_eq E he hq k c v (g:=H j) le_rfl
  filter_upwards [ha,hc] with w hw hv
  refine tendsto_pi_nhds.mpr fun i => ?_
  rcases Fin.eq_self_or_eq_succAbove k i with rfl|⟨a,rfl⟩
  · exact hw
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun j => congrFun (hv (φ (ψ j))) a)

theorem approaches (he : E.ContinuousPaths) (hq : 0 < q) (hh : March.Fine H)
    (k : Fin (q+1)) (b l : ℝ) (z x : Space (q+1)) (hx : x k = 0) :
    Draw.Approaches E.P (Draw.terminal k b l z x E.brown H) (complete E k b l z x) := by
  intro φ hφ
  obtain ⟨ψ,hψ,hu⟩ := left_tends E he hq hh k (2*l) (input k b x) hφ
  refine ⟨ψ,hψ,?_⟩
  have h : ∀ᵐ w ∂E.P, ∀ j, Draw.terminal k b l z x E.brown H j w =
      pack 1 (signal E k z 1 w) (unscale k (input k b x) x 1
        (left E k (2*l) (input k b x) (times (H j)) (H j).size w)) := by
    refine ae_all_iff.mpr fun j => ?_
    simpa only [Draw.terminal,(H j).last] using at_node E he hq k b l z x hx (g:=H j) le_rfl
  filter_upwards [hu,h] with w hw hv
  simp only [hv]
  have hp : Continuous (pack 1 (signal E k z 1 w) (d:=q+1)) := by
    refine continuous_pi fun i => ?_
    cases i with
    | none => exact continuous_const
    | some a =>
      cases a with
      | none => exact continuous_const
      | some i => exact continuous_apply i
  exact ((hp.comp (unscale_cont k (input k b x) x 1)).tendsto _).comp hw

#print axioms left_tends
#print axioms approaches

end ShadowLaw
end
end Landau.Sharp
