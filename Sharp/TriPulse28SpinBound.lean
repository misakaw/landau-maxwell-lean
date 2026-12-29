module
public import Sharp.TriPulse28Step
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriPulse
open Landau.Velocity.Atom Landau.Dynamics

variable {h q δ η t θ : ℝ}

open TriMoment TriMoment.Rotation
open HighLaw28 (phase angularFrequency)

def cap (p z : V) := 1 + r2 p + r2 z
def splitCost (f : Bool → ℝ) := (f false + f true)/2
def spinCost (h : ℝ) (k : V) :=
  splitCost fun j => cap (hotP j h k) (hotZ j h k) +
    splitCost (fun b => cap (coolP h (hot j b h k)) (coolZ h (hot j b h k)))

theorem ray_bound (h : ℝ) (k p z x : V) : ‖ray h k p z x‖ ≤ cap p z * (1+r2 x) := by
  refine (paired_bound _ _ _ _).trans ?_
  unfold cap
  have hx := sq_nonneg (|phase p x|-1/2)
  rw [sub_sq,sq_abs] at hx
  linarith only [hx,HighLaw28.phase_sq_bound p x,HighLaw28.phase_sq_bound z x,
    r2_nonneg p,r2_nonneg z,r2_nonneg x,sq_nonneg (phase z x)]

theorem split_norm {f : Bool → ℂ} {g : Bool → ℝ} {a : ℝ} (h : ∀ b, ‖f b‖ ≤ g b * a) :
    ‖half f‖ ≤ splitCost g * a := by
  rw [half,norm_div,Complex.norm_ofNat,splitCost]
  linarith only [norm_add_le (f false) (f true),h true,h false]

theorem spin_bound (h : ℝ) (k x : V) :
    ‖spinRate h k x‖ ≤ spinCost h k * (1+r2 x) := by
  refine split_norm fun j => ?_
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (ray_bound _ _ _ _ _)
    (split_norm fun _ => ray_bound _ _ _ _ _))

variable {E : Type*} [TopologicalSpace E] {a : E → ℝ} {k p z x : E → V}

attribute [local fun_prop] Real.continuous_sinc

@[fun_prop] theorem hotP_cont (j : Bool) (ha : Continuous a) (hk : Continuous k) :
    Continuous (fun u => hotP j (a u) (k u)) := by
  apply continuous_pi
  intro i
  cases j <;> fin_cases i <;> simp [hotP,factor] <;> fun_prop

@[fun_prop] theorem hotZ_cont (j : Bool) (ha : Continuous a) (hk : Continuous k) :
    Continuous (fun u => hotZ j (a u) (k u)) := by
  apply continuous_pi
  intro i
  cases j <;> fin_cases i <;> simp [hotZ,rho,factor] <;> fun_prop

@[fun_prop] theorem coolP_cont (ha : Continuous a) (hk : Continuous k) :
    Continuous (fun u => coolP (a u) (k u)) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [coolP,amp] <;> fun_prop

@[fun_prop] theorem coolZ_cont (ha : Continuous a) (hk : Continuous k) :
    Continuous (fun u => coolZ (a u) (k u)) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [coolZ,amp] <;> fun_prop

@[fun_prop] theorem hot_cont (j b : Bool) (ha : Continuous a) (hk : Continuous k) :
    Continuous (fun u => hot j b (a u) (k u)) := by
  apply continuous_pi
  intro i
  cases j <;> cases b <;> fin_cases i <;>
    simp [hot,applyLetter,damp,turn,signSine,sine,rho,factor,Matrix.mulVec,dotProduct,
      Fin.sum_univ_succ] <;> fun_prop

#print axioms spin_bound
#print axioms hot_cont

end TriPulse
end
end Landau.Sharp
