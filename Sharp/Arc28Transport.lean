module
public import Sharp.Arc28Factors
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


variable {Q H E : ℝ → ℝ} {W : ℝ → State}

structure Velocities (x z : ℝ) (W : ℝ → State) : Prop where
  zr : Speed x z (fun r => W r .zr) (W x .dzr)
  zi : Speed x z (fun r => W r .zi) (W x .dzi)
  lr : Speed x z (fun r => W r .lr) (W x .dlr)
  li : Speed x z (fun r => W r .li) (W x .dli)

theorem Speed.replace {F G : ℝ → ℝ} (hf : Speed x z F s) (he : ∀ r, F r = G r) (hu : s = t) :
    Speed x z G t := by rw [← funext he,← hu]; exact hf

theorem Changes.transport (hh : Changes x z Q H E) (hw : Velocities x z W) :
    Velocities x z (fun r => step (Q r) (H r) (E r) (W r)) := by
  constructor
  · apply ((hw.zr.add (hh.first.mul hw.zr)).sub (hh.turn.mul hw.zi)).replace
    · intro r
      simp only [step,jets,Jet.eval]
      ring
    simp only [step,jets,Jet.eval]
    ring
  · apply ((hw.zi.add (hh.first.mul hw.zi)).add (hh.turn.mul hw.zr)).replace
    · intro r
      simp only [step,jets,Jet.eval]
      ring
    simp only [step,jets,Jet.eval]
    ring
  · apply (((hw.lr.add (hh.second.mul hw.lr)).add hh.forcing).sub
      (hh.doubleTurn.mul hw.li)).replace
    · intro r
      simp only [step,jets,Jet.eval]
      ring
    simp only [step,jets,Jet.eval]
    ring
  · apply ((hw.li.add (hh.second.mul hw.li)).add (hh.doubleTurn.mul hw.lr)).replace
    · intro r
      simp only [step,jets,Jet.eval]
      ring
    simp only [step,jets,Jet.eval]
    ring

variable {N : ℕ}

theorem track_velocities (h : Range (rootQ x) y) (hn : 0 < N) (i : ℕ) (σ : BoolPattern i) :
    Velocities x (omega (rootQ x)) (fun r => track (rootQ r) N i σ) := by
  induction i with
  | zero =>
    exact ⟨Speed.const 1,Speed.const 0,Speed.const 0,Speed.const 0⟩
  | succ i ih =>
    exact (changes_grid h hn i (-boolSign (σ 0))).transport (ih (fun j => σ j.succ))

theorem sample_velocities (h : Range (rootQ x) y) (hn : 0 < N) (i : Fin (count N)) :
    Velocities x (omega (rootQ x)) (fun r => sample N r i) :=
  track_velocities h hn N (signsAt N i)

#print axioms Changes.transport
#print axioms sample_velocities

end Arc

end
end Landau.Sharp
