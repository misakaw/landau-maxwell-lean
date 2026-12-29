module
public import Sharp.TangentModel28
public import Sharp.Vista29Strip
public import Sharp.March29Grid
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

def coldScale (q : ℕ) := Real.sqrt (2*base q)
def hotScale (q : ℕ) := 2*Real.sqrt (base q)

def input (k : Fin (q+1)) (b : ℝ) (x : Space (q+1)) : Space (q+1) :=
  fun i => if i=k then Real.sqrt (base q)*b else coldScale q*x i

def unscale (k : Fin (q+1)) (v x : Space (q+1)) (r : ℝ) (y : Space (q+1)) : Space (q+1) :=
  fun i => if i=k then (y k+2*v k*r)/hotScale q else x i + y i/coldScale q

def observation (k : Fin (q+1)) (l : ℝ) (v x : Space (q+1)) :=
  (Moving.tangent k (2*l) v).map (unscale k v x 1)

theorem coldScale_pos (hq : 0 < q) : 0 < coldScale q :=
  Real.sqrt_pos.mpr (mul_pos (by norm_num) (Tangent.base_pos hq))

theorem hotScale_pos (hq : 0 < q) : 0 < hotScale q :=
  mul_pos (by norm_num) (Real.sqrt_pos.mpr (Tangent.base_pos hq))

theorem unscale_cont (k : Fin (q+1)) (v x : Space (q+1)) (r : ℝ) :
    Continuous (unscale k v x r) := by
  refine continuous_pi fun i => ?_
  unfold unscale
  split <;> fun_prop

theorem preserved (k : Fin (q+1)) (l : ℝ) (v x : Space (q+1)) :
    MeasurePreserving (unscale k v x 1) (Moving.tangent k (2*l) v) (observation k l v x) :=
  ⟨(unscale_cont k v x _).measurable,rfl⟩

instance (k : Fin (q+1)) (l : ℝ) (v x : Space (q+1)) :
    IsProbabilityMeasure (observation k l v x) :=
  (Measure.isProbabilityMeasure_map_iff (unscale_cont k v x 1).aemeasurable).mpr inferInstance

theorem input_hot (k : Fin (q+1)) (b : ℝ) (x : Space (q+1)) :
    input k b x k = Real.sqrt (base q)*b := by simp [input]

theorem input_cold (k : Fin (q+1)) (b : ℝ) (x : Space (q+1)) (i : Fin q) :
    side k (input k b x) i = coldScale q*side k x i := by
  simp [side,input,Fin.succAbove_ne]

theorem unscale_zero (k : Fin (q+1)) (v : Space (q+1)) (hx : x k = 0) :
    unscale k v x 0 0 = x := by
  funext i
  by_cases hi : i=k <;> simp [unscale,hi,hx]

#print axioms unscale_cont
#print axioms preserved

end ShadowLaw
end
end Landau.Sharp
