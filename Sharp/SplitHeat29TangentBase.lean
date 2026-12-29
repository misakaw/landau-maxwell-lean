module
public import Sharp.SplitHeat29LineUniform
public import Sharp.SplitHeat29OrbitComparison
public import Sharp.ShiftAbsorbed28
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

/-- Increase the axial heat by δs while keeping both line weights. -/
def gauge (T δ : ℝ) : Profile where
  H := (trialHeat T).H
  D := (trialHeat T).D
  κ := 1/2
  axial s := (trialHeat T).axial s + δ*s
  speed s := (trialHeat T).speed s + δ

def target (k : Fin d) (T : ℝ) := axis k (hotWeight T) (coldWeight T)
def scheme (μ : Measure (Space d)) (k : Fin d) (T : ℝ) :=
  Orbit.clock.scheme μ k (target k T) T
def hotP (d : ℕ) (T : ℝ) := BeamModel.R d (hotWeight T) (coldWeight T) T
def coldP (d : ℕ) (T : ℝ) := BeamModel.L d (hotWeight T) (coldWeight T) T

theorem gauge_valid (μ : Measure (Space d)) (k : Fin d) (T δ : ℝ) :
    (gauge T δ).Valid (scheme μ k T) T := by
  refine ⟨⟨by simp [gauge,trialHeat],fun s _ => heat_side T s,
    (Orbit.clock_valid T).positive⟩,by simp [gauge,trialHeat],?_⟩
  intro s _
  exact ((heat_axis T s).add ((hasDerivAt_id' s).const_mul δ)).congr_deriv
    (by simp [gauge])

theorem target_pos (ht : 0 < T) (k i : Fin d) : 0 < target k T i := by
  unfold target axis coldWeight hotWeight
  split <;> positivity

theorem target_level (k : Fin d) (T : ℝ) : Level k (target k T) :=
  fun i j hi hj => by simp [target,axis,hi,hj]

theorem scheme_weights (μ : Measure (Space d)) (k : Fin d) (T s : ℝ) :
    (scheme μ k T).p s = axis k (hotP d T s) (coldP d T s) :=
  weights _ _ _ _ _

theorem scheme_force (hd : 2 ≤ d) (μ : Measure (Space d)) (k : Fin d) (T s : ℝ) :
    (scheme μ k T).q s = axis k (Orbit.clock.c s*(coldP d T s-2*hotP d T s))
      (Orbit.clock.c s*(beta d*hotP d T s-Axial.n (order d)*coldP d T s)) := by
  rw [Scheme.q,scheme_weights]
  exact source_pair hd k _ _ _

#print axioms gauge_valid
#print axioms scheme_force

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
