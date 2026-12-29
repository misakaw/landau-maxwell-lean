module
public import Sharp.ShadowLaw29Rates
public import Sharp.Draw29Scale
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
variable {g : Grid 1} {H : ℕ → Grid 1}
open Increment (drivers pack State)
variable (E : Experiment (q+1))

def signal (k : Fin (q+1)) (z : Space (q+1)) (t : ℝ) (w : Records (q+1)) :=
  spin k (fun a => E.brown a t w) ⬝ᵥ z

theorem measurable_signal (k : Fin (q+1)) (z : Space (q+1)) (t : ℝ) :
    Measurable (signal E k z t) := by
  unfold signal spin dotProduct Tangent.dot
  have hb := E.brown_meas
  fun_prop

theorem signal_zero (k : Fin (q+1)) (z : Space (q+1)) :
    ∀ᵐ w ∂E.P, signal E k z 0 w = 0 := by
  filter_upwards [E.brown_zero] with w hw
  simp [signal,spin,dotProduct,Tangent.dot,hw]

theorem spin_sub (k : Fin (q+1)) (s t : ℝ) (w : Records (q+1)) :
    spin k (brownStep E.brown s t w) =
      spin k (fun a => E.brown a t w) - spin k (fun a => E.brown a s w) := by
  funext i
  simp only [spin,brownStep,Tangent.dot,mul_sub,Finset.sum_sub_distrib,Pi.sub_apply]

theorem signal_step (k : Fin (q+1)) (z : Space (q+1)) (s t : ℝ) (w : Records (q+1)) :
    signal E k z s w + (spin k (brownStep E.brown s t w) ⬝ᵥ z) = signal E k z t w := by
  rw [spin_sub,sub_dotProduct]
  unfold signal
  ring

theorem driver_step (k : Fin (q+1)) (s t : ℝ) (w : Records (q+1)) :
    drivers k (Draw.raw E.brown s t w) =
      Increment.pair (spin k (brownStep E.brown s t w)) (cart (brownStep E.brown s t w)) := by
  rw [driver_eq,Draw.raw,Draw.inverse]

#print axioms signal_zero
#print axioms signal_step
#print axioms driver_step

end ShadowLaw
end
end Landau.Sharp
