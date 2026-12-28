module
public import Sharp.TriMoment28Action
public import Sharp.TriMoment28Tree
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

namespace Rotation

open Arc (Speed clock lost)

structure ColumnMotion (x z : ℝ) (W : ℝ → State) : Prop where
  a : Speed x z (fun r => W r 0) (W x 3)
  b : Speed x z (fun r => W r 1) (W x 4)
  c : Speed x z (fun r => W r 2) (W x 5)

structure MatrixMotion (x z : ℝ) (W : ℝ → State) : Prop where
  a : Speed x z (fun r => W r 6) (W x 0)
  b : Speed x z (fun r => W r 7) (W x 1)
  c : Speed x z (fun r => W r 8) (W x 2)
  d : Speed x z (fun r => W r 9) (W x 3)
  e : Speed x z (fun r => W r 10) (W x 4)
  zero : ∀ r, W r 5 = 0

variable {x z : ℝ} {Q H E : ℝ → ℝ} {W : ℝ → State}

def Along (x z : ℝ) (Q H E : ℝ → ℝ) :=
  Changes x z (fun r => main (Q r) (H r) (E r)) (dot (Q x) (H x) (E x))

theorem ColumnMotion.carry (hw : ColumnMotion x z W) (j : Bool) (hh : Along x z Q H E) :
    ColumnMotion x z (fun r => rule.step .column j (Q r) (H r) (E r) (W r)) := by
  have hs : (fun r => rule.step .column j (Q r) (H r) (E r) (W r)) =
      fun r => update (main (Q r) (H r) (E r)) (dot (Q r) (H r) (E r)) .column j 1 (W r) :=
    funext (fun _ => funext (fun _ => step_eq _ _ _ _ _ _ _ (by simp)))
  rw [hs]
  unfold Along at hh
  exact ⟨hh.column j 0 hw.a hw.b hw.c,hh.column j 1 hw.a hw.b hw.c,hh.column j 2 hw.a hw.b hw.c⟩

theorem MatrixMotion.carry (hw : MatrixMotion x z W) (j : Bool) (hh : Along x z Q H E) :
    MatrixMotion x z (fun r => rule.step .covariance j (Q r) (H r) (E r) (W r)) := by
  have hs : (fun r => rule.step .covariance j (Q r) (H r) (E r) (W r)) =
      fun r => update (main (Q r) (H r) (E r)) (dot (Q r) (H r) (E r)) .covariance j 1 (W r) := by
    funext r i
    apply step_eq
    intro _ hi
    rw [show i = (5 : Coord) from Fin.ext hi]
    exact hw.zero r
  rw [hs]
  unfold Along at hh
  have eq := fun n => hh.matrix j n hw.a hw.b hw.c hw.d hw.e
  exact ⟨eq 0,eq 1,eq 2,eq 3,eq 4,fun _ => rfl⟩

variable {N : ℕ}

theorem Grid.along (g : Grid x z Q) (hn : 0 < N) (i : ℕ) (b : Bool) :
    Along x z (fun r => clock (Q r) N i) (fun r => lost (Q r) N i)
      (fun r => signSine b (lost (Q r) N i)) :=
  changes (g.node hn i) (g.gap hn i) (g.turn hn i b) (lost_le g.domain hn i).2

theorem Grid.columns (g : Grid x z Q) (hn : 0 < N) (w : State)
    (hu : w 3 = 0) (hv : w 4 = 0) (hw : w 5 = 0)
    (i : ℕ) (σ : Pattern i) :
    ColumnMotion x z (fun r => track rule .column w (Q r) N i σ) := by
  induction i with
  | zero =>
    simp only [track]
    exact ⟨(Speed.const _).change hu.symm,(Speed.const _).change hv.symm,
      (Speed.const _).change hw.symm⟩
  | succ i ih =>
    exact (ih (fun j => σ j.succ)).carry (σ 0).1 (g.along hn i (σ 0).2)

theorem Grid.covariances (g : Grid x z Q) (hn : 0 < N) (i : ℕ) (σ : Pattern i) :
    MatrixMotion x z (fun r => track rule .covariance (initial 99) (Q r) N i σ) := by
  induction i with
  | zero =>
    exact ⟨Speed.const 0,Speed.const 0,Speed.const 0,Speed.const 0,Speed.const 0,fun _ => rfl⟩
  | succ i ih =>
    exact (ih (fun j => σ j.succ)).carry (σ 0).1 (g.along hn i (σ 0).2)

end Rotation

#print axioms Rotation.Grid.columns
#print axioms Rotation.Grid.covariances

end
end Landau.Sharp.TriMoment
