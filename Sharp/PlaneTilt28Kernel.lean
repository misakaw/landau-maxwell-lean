module
public import Sharp.PlaneTilt28Single
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneTilt

open PlaneMix PlaneAxis PlaneBox PlaneHeat

variable {x y p : ℝ}


open Landau.Dynamics Landau.Velocity.Atom
variable {η : Measure (Space 2)} {j : Fin 2} {δ : ℝ}

/-- The prescribed matrix uses only the diffusion in the chosen direction.
No initial probability law enters the following definitions. -/
def matrix (j : Fin 2) (δ r : ℝ) (i : Fin 2) :=
  1+Real.exp (-8*r)*(if i=j then δ-1 else 1-δ)

theorem matrix_cont (j : Fin 2) (δ : ℝ) (i : Fin 2) :
    Continuous (fun r => matrix j δ r i) := by
  unfold matrix
  fun_prop

def kernel (j : Fin 2) (δ : ℝ) (v : Space 2) : Curve 2 :=
  (maxwellSystem (matrix j δ) (matrix_cont j δ)).curve (Measure.dirac v) 1

def pointEntropy (j : Fin 2) (δ t : ℝ) (v : Space 2) (a : ℝ) :=
  entropyAt (kernel j δ (v j • e j + a • Shift.off j v)) t

theorem matrix_identity (hs : Standard η) (hj : δ = diffusivity η j) :
    prescribed η = matrix j δ := by
  funext r i
  rw [prescribed,matrix,thermalFactor,show relaxationRate 2 = 8 by
    norm_num [relaxationRate,order] ]
  by_cases hi : i=j
  · rw [hi,ite_eq_left rfl,hj]
  rw [ite_eq_right hi,other hs hi,hj]
  ring

theorem kernel_identity (hs : Standard η) (hj : δ = diffusivity η j) (v : Space 2) :
    tagLaw η v 1 = kernel j δ v := by
  unfold tagLaw Atom.physical kernel
  congr 2
  exact matrix_identity hs hj

theorem point_identity (hs : Standard η) (hj : δ = diffusivity η j) (v : Space 2) (t : ℝ) :
    Shift.dilation η j t v = pointEntropy j δ t v := by
  funext a
  rw [Shift.dilation,pointEntropy,kernel_identity hs hj]

#print axioms point_identity

end PlaneTilt

end
end Landau.Sharp
