module
public import Sharp.ChordAxis
public import Sharp.ClockEuler
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Chord

def scalar (c : ℝ → ℝ) (s : ℝ) : Space d := fun _ => c s

def oneMode (m : Space d) (c : ℝ → ℝ) (s : ℝ) : Space d := fun i => c s*m i

def integrated (L : ℝ) (c : ℝ → ℝ) (h : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => clockEuler L 4 (fun s => 2*c s) h (integrated L c h k) k

theorem integrated_succ (L : ℝ) (c : ℝ → ℝ) (h : ℝ) (k : ℕ) :
    integrated L c h (k+1) =
    (1-L*h+4*h^2)*integrated L c h k + h*(2*c (k*h)) := rfl

variable [NeZero d]

theorem energy_step (M : ℝ → Space d) (h : ℝ) (k : ℕ) (p : Space d) :
    paths d (k+1) (fun w => energyOf M h w p) =
    uniform (fun a => paths d k (fun w => energyOf M h w (dual h a p))) +
    2*h*diagonalForm (M (k*h)) p := by
  rw [paths_succ,← input_mean,← uniform_add]
  refine congrArg uniform (funext fun a => ?_)
  rw [← (paths d k).const (input _ _ _ _),← (paths d k).add]
  apply paths_congr
  intro w hw
  rw [energyOf,hw]

theorem scalar_mean (hd : 2 ≤ d) (hh : 0 ≤ h)
    (c : ℝ → ℝ) (k : ℕ) (p : Space d) :
    paths d k (fun w => energyOf (scalar c) h w p) = integrated 2 c h k * r2 p := by
  induction k generalizing p with
  | zero => exact (zero_mul _).symm
  | succ k ih =>
    rw [energy_step,integrated_succ]
    have he : diagonalForm (scalar c (k*h)) p = c (k*h)*r2 p := diag_const _ _
    simp_rw [ih,uniform_mul,dual_norm hd hh,he]
    unfold turnScale
    ring

theorem mode_mean (hd : 2 ≤ d) (hh : 0 ≤ h) (m : Space d)
    (hm : ∑ i, m i = 0) (c : ℝ → ℝ) (k : ℕ) (p : Space d) :
    paths d k (fun w => energyOf (oneMode m c) h w p) =
    integrated (4+2/order d) c h k * diagonalForm m p := by
  induction k generalizing p with
  | zero => exact (zero_mul _).symm
  | succ k ih =>
    rw [energy_step,integrated_succ]
    have he : diagonalForm (oneMode m c (k*h)) p = c (k*h)*diagonalForm m p := by
      simp only [diagonalForm,oneMode,Finset.mul_sum,mul_assoc]
    simp_rw [ih,uniform_mul,dual_diag hd hh,hm,he]
    unfold modeScale
    ring

#print axioms scalar_mean
#print axioms mode_mean

end Chord

end
end Landau.Sharp
