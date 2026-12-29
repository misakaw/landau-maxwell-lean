module
public import Sharp.SplitHeat29TangentMask
public import Sharp.SplitHeat29TangentData
public import Sharp.SplitHeat29TangentLabel
public import Sharp.SplitHeat29TangentEndpoint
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

def quad (p a b β v m Y : ℝ) :=
  (1/p)*(2*a+a^2*v+(a+b)^2*m) - 2*a*Y - 2*b*β*m

def forceTerm (μ : Measure (Space d)) (k : Fin d) (t : ℝ) (h : Space d) (i : Fin d) :=
  Orbit.clock.u t*(clockVarHalf μ t i-2*meanSq μ t i) + h i +
    Ray.Jpool μ k t i/2 + Orbit.clock.u t*Orbit.spread k (clockTemp μ t) i

def entry (μ : Measure (Space d)) (k : Fin d) (t : ℝ) (h p q b : Space d) (i : Fin d) :=
  quad (p i) (q i) (b i) (Orbit.β k (Orbit.clock.u t) (1/2) i)
    (clockVar μ t i) (meanSq μ t i) (forceTerm μ k t h i)

theorem row_sum (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (k : Fin d) (h p q b I : Space d) :
    balance (adjusted (prescribed μ t) (Orbit.clock.u t) h) p q b I
      (clockTemp μ t) (meanSq μ t) (Orbit.clock.u t) -
      Ray.response μ k t q b -
      2*Orbit.clock.u t*Orbit.toll k (clockTemp μ t) (meanSq μ t) q b -
      (∑ i, 2*h i*I i) =
      (∑ i, entry μ k t h p q b i) + (∑ i, (1/p i-2*h i)*I i) := by
  unfold balance Ray.response Orbit.toll
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hx := (Orbit.clock_valid t).positive t ⟨ht,le_rfl⟩
  rw [SplitHeat.change_adjust hd hs]
  have he : clockVar μ t i = clockTemp μ t i-meanSq μ t i := rfl
  rw [entry,quad,forceTerm,Orbit.β,he]
  field_simp
  ring

theorem info_sum (k : Fin d) (t δ : ℝ) (I : Space d) :
    (∑ i, (1/target k t i-2*(gauge t δ).shift k t i)*I i) = -2*δ*t*I k := by
  rw [Finset.sum_eq_single k]
  · simp only [target,Profile.shift,axis,two,ite_true,gauge,matchH]
    ring
  · intro i _ hi
    simp only [target,Profile.shift,axis,two,ite_eq_right hi,gauge,matchC]
    ring
  simp

#print axioms row_sum
#print axioms info_sum

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
