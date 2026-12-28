module
public import Sharp.Arc28Mesh
public import Sharp.AngleLaw28Fourier
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


variable {N : ℕ}

/-- The first sign in the pattern controls the final step. We use
the opposite sign in physical space from the one on frequencies. -/
def track (q : ℝ) (N : ℕ) : (i : ℕ) → BoolPattern i → State
  | 0, _ => initial
  | i+1, σ => step (clock q N i) (lost q N i)
      (-boolSign (σ 0)*sine (lost q N i)) (track q N i (fun j => σ j.succ))

def terminal (q : ℝ) (N : ℕ) := track q N N

def uniform {N : ℕ} (f : BoolPattern N → ℝ) : ℝ :=
  (Fintype.card (BoolPattern N) : ℝ)⁻¹ * ∑ σ, f σ

theorem uniform_succ (f : BoolPattern (N+1) → ℝ) :
    uniform f = (uniform (fun σ : BoolPattern N => f (Fin.cons true σ))+
      uniform (fun σ : BoolPattern N => f (Fin.cons false σ)))/2 := by
  have hh := patternMean_succ (N:=N) (fun σ => (f σ : ℂ))
  apply Complex.ofReal_injective
  push_cast [uniform]
  exact hh

theorem track_eval (q : ℝ) (N : ℕ) (i : ℕ) (f : State → ℝ) :
    process q N i f = uniform (fun σ => f (track q N i σ)) := by
  induction i generalizing f with
  | zero =>
    change f initial = _
    simp [uniform,track]
  | succ i ih =>
    let h := lost q N i
    let Q := clock q N i
    let g := fun w => (f (step Q h (sine h) w)+f (step Q h (-sine h) w))/2
    change process q N i g = _
    rw [ih,uniform_succ]
    have htrue (σ : BoolPattern i) :
        track q N (i+1) (Fin.cons true σ) = step Q h (-sine h) (track q N i σ) := by
      simp [track,Q,h,boolSign]
    have hfalse (σ : BoolPattern i) :
        track q N (i+1) (Fin.cons false σ) = step Q h (sine h) (track q N i σ) := by
      simp [track,Q,h,boolSign]
    simp only [htrue,hfalse,uniform,g,← Finset.sum_div,Finset.sum_add_distrib]
    ring

theorem moment_identity (q : ℝ) (N : ℕ) (i : Key) :
    (atEnd q N).moments i = uniform (fun σ => features (terminal q N σ) i) :=
  track_eval q N N _

theorem moment_convergence {Q : ℕ → ℝ} {N : ℕ → ℕ} (hn : Tendsto N atTop atTop)
    (hr : ∀ᶠ n in atTop, Q n ∈ Icc (1/2:ℝ) 1) (hq : Tendsto Q atTop (𝓝 q)) (i : Key) :
    Tendsto (fun n => uniform (fun σ => features (terminal (Q n) (N n) σ) i))
      atTop (𝓝 (solution q i)) := by
  simpa only [moment_identity] using tendsto_pi_nhds.mp (convergence_end hn hr hq) i

#print axioms moment_convergence

end Arc

end
end Landau.Sharp
