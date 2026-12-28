module
public import Sharp.TangentShape28
public import Landau.BrownianRealization
public import Landau.PhysicalFields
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


def model (j : Fin (q+1)) (c : ℝ) (v : Space (q+1)) : Model (q+1) :=
  ⟨Moving.system j 0 v (Moving.edge j c), (Moving.affine _ _ _ _).controlled, 0⟩

def axial (q : ℕ) (c t : ℝ) := c + 4*base q*t

def bath (j : Fin (q+1)) (c t : ℝ) (i : Fin (q+1)) :=
  if i = j then axial q c t else base q

def coeff (j : Fin (q+1)) (c : ℝ) (v : Space (q+1)) :=
  fields (bath j c) (Moving.spin j 0 v)

theorem order_eq (q : ℕ) : order (q+1) = (q:ℝ) := by simp [order]

theorem rate_eq (q : ℕ) : relaxationRate (q+1) = 4*base q := by
  rw [relaxationRate,order_eq,base,Nat.cast_add,Nat.cast_one]
  ring

theorem bath_eq (j : Fin (q+1)) (c t : ℝ) (i : Fin (q+1)) :
    Moving.temperature j 0 (Moving.edge j c) t i = bath j c t i := by
  rw [Moving.temperature_zero,rate_eq]
  by_cases hi : i = j
  · simp only [Moving.edge,bath,hi,ite_true,axial]; ring
  simp [Moving.edge,bath,hi,order_eq,base]

theorem represents (j : Fin (q+1)) (c : ℝ) (v : Space (q+1)) :
    Represents (model j c v).sys (coeff j c v) := by
  refine represents_fields _ _ _ (fun i k x => ?_) (fun i x => ?_) (fun i t x => ?_)
    (fun _ _ _ _ => rfl)
  · simp only [Moving.spin,neg_sub]
  · simp only [Moving.spin,sub_self]
  · change (Real.sqrt (2*count (q+1)) * Real.sqrt
        (Moving.temperature j 0 (Moving.edge j c) t i)) • e i = _
    rw [bath_eq]

theorem drift (j : Fin (q+1)) (c : ℝ) (v x : Space (q+1)) :
    (model j c v).sys.drift x = (-2 * v j) • e j := by
  ext i
  by_cases hi : i = j
  · simp [model,Moving.system,scaledDrift,Moving.start,driftScale,Moving.base,hi,e]
  simp [model,Moving.system,scaledDrift,Moving.start,hi,e,Ne.symm hi]

theorem zero_fromAtom (j : Fin (q+1)) (v x : Space (q+1)) (i : Fin (q+1)) :
    fromAtom (Moving.frame j) (Moving.start j 0 v) 0 x i = if i = j then v i else 0 := by
  simp [fromAtom,stretch,Atom.width,Moving.start]

theorem spin_j (v x : Space (q+1)) {i : Fin (q+1)} (hi : i ≠ j) :
    Moving.spin j 0 v j i x = v j • e i - (x i+v i) • e j := by
  simp [Moving.spin,Moving.axialPart,hi,zero_fromAtom]

theorem spin_zero (v x : Space (q+1)) {i k : Fin (q+1)} (hi : i ≠ j) (hk : k ≠ j) :
    Moving.spin j 0 v i k x = 0 := by
  simp [Moving.spin,Moving.axialPart,hi,hk,zero_fromAtom]

variable (E : Experiment (q+1))

theorem terminal_law (j : Fin (q+1)) (c : ℝ) (v : Space (q+1)) :
    E.P.map (E.path (model j c v) 1) = Moving.tangent j c v :=
  E.path_law _ zero_le_one

theorem solves (he : E.ContinuousPaths) (j : Fin (q+1)) (c : ℝ) (v : Space (q+1)) :
    IntegralEquation E.P (fun _ => (-2 * v j) • e j) (coeff j c v) E.brown
      (E.path (model j c v)) (fun _ => 0) := by
  have h := E.solves he (model j c v) (Moving.affine _ _ _ _) (represents j c v)
  rw [show (model j c v).sys.drift = _ from funext (drift j c v)] at h
  exact h

#print axioms solves

end Tangent

end
end Landau.Sharp
