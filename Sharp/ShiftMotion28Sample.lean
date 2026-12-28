module
public import Sharp.ShiftMotion28Moments
public import Sharp.ShiftFrame28
public import Landau.SampleFlow
public import Landau.PathObservation
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {d : ℕ}

namespace Shift

 theorem maxwell_move_sub (M : ℝ → Fin d → ℝ)
    (hM : ∀ i, Continuous (fun t => M t i)) (δ s : ℝ)
    (a : Event d) (x y : Space d) :
    move δ (x-y)
      ((maxwellSystem M hM).drift x-(maxwellSystem M hM).drift y)
      ((maxwellSystem M hM).noise a.1 s x-(maxwellSystem M hM).noise a.1 s y) a.2 =
    Chord.turn δ a (x-y) := by
  rcases a with ⟨c,b⟩
  rcases c with i | ⟨i,j⟩
  · ext l; simp [move,maxwellSystem,maxwellNoise,Chord.turn]; ring
  · cases b <;> ext l <;>
      simp [move,maxwellSystem,maxwellNoise,Chord.turn,Chord.spinCoeff,
        spinVec,smul_smul,sub_smul] <;> ring

theorem maxwell_sample_diff (M : ℝ → Fin d → ℝ)
    (hM : ∀ i, Continuous (fun t => M t i)) (δ : ℝ)
    (x y : Space d) (k : ℕ) (w : Seed d) :
    (maxwellSystem M hM).sample δ x k w - (maxwellSystem M hM).sample δ y k w =
      Chord.Shift.run δ (Chord.Shift.finiteHistory k w) (x-y) := by
  induction k with
  | zero => simp [Chord.Shift.finiteHistory, System.sample, Chord.Shift.run,
      Landau.Velocity.Walk.iterateSeed]
  | succ k ih =>
      rw [Chord.Shift.finiteHistory_succ,sample_move,sample_move,move_diff]
      calc
        move δ _ _ _ _ = Chord.turn δ (w k)
            ((maxwellSystem M hM).sample δ x k w -
              (maxwellSystem M hM).sample δ y k w) :=
          maxwell_move_sub M hM δ (k*δ) (w k)
            ((maxwellSystem M hM).sample δ x k w)
            ((maxwellSystem M hM).sample δ y k w)
        _ = Chord.Shift.run δ (w k :: Chord.Shift.finiteHistory k w) (x-y) := by
          rw [ih]
          rfl

end Shift

end
end Landau.Sharp
