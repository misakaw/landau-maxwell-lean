module
public import Sharp.SplitHeat29LineDerivative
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

namespace BeamModel
open Turn Two Landau.Velocity.Walk
variable {i j k : Fin d} {T : ℝ} {G : Profile} {p : Space d}

def principal (d : ℕ) (t x : ℝ) := 2*(Line.top d t x 0+order d*Line.low d t x 0)

theorem end_pair (hd : 2 ≤ d) (hs : Standard μ) (hk : AxialData μ k)
    (G : Profile) (t x r l : ℝ) :
    (∑ i, (2*Delta.α μ k t x 0 0 i -
      axis k r l i*Delta.floor μ k t x (G.shift k t i) 0 i)) =
      principal d t x - baseValue d t x r l (G.axial t) (G.H t) := by
  rw [Finset.sum_sub_distrib]
  have h₁ : ∑ i, 2*Delta.α μ k t x 0 0 i = principal d t x := by
    rw [← Finset.mul_sum,Line.project hd hs hk,axis_sum]
    rfl
  rw [h₁]
  congr 1
  rw [baseValue,mul_assoc (order d) l]
  apply combine k
  · rw [Delta.floor,Line.project hd hs hk,hk.var hs,hk.means hs,Delta.β]
    simp only [axis,ite_true,Profile.shift,two,Line.cap,Line.base,zero_mul,add_zero]
    ring
  intro i hi
  rw [Delta.floor,Line.project hd hs hk,hk.var hs,hk.means hs]
  simp only [axis,ite_eq_right hi,Profile.shift,two,mul_zero,add_zero,E]

def path (G : Profile) (d : ℕ) (w z T t : ℝ) :=
  baseValue d t (Orbit.clock.u t) (R d w z T t) (L d w z T t) (G.axial t) (G.H t)

theorem path_zero (G : Profile) (d : ℕ) (w z T : ℝ) :
    path G d w z T 0 = 0 := by
  have hv : Line.cap d 0 = 0 := by
    simp [Line.cap,Axial.cap,Axial.u,Axial.r,Axial.timeX,thermalFactor]
    ring
  simp [path,baseValue,hv,(Orbit.clock_valid T).initial,E,thermalFactor]

theorem path_top (G : Profile) (d : ℕ) (w z T : ℝ) :
    path G d w z T T =
      baseValue d T (Orbit.clock.u T) w z (G.axial T) (G.H T) := by
  rw [path,R,L,weight_top,weight_top]

#print axioms end_pair
#print axioms path_zero

end BeamModel

end SplitHeat
end Dual
end
end Landau.Sharp
