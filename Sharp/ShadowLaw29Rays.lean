module
public import Sharp.ShadowLaw29Tests
public import Sharp.ShiftRadial28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace ShadowLaw
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Tangent (base side)
open scoped Matrix BigOperators
variable {q : ℕ} {k i j : Fin (q+1)} {n N : ℕ}
    {r s t b l h θ : ℝ} {x u z v : Space (q+1)}
open Landau.Sharp.Tangent (left proc localStep)
variable {g : Grid 1} {H : ℕ → Grid 1}
open Increment (drivers pack State)
variable (E : Experiment (q+1))
open Vista (hotAt coldAt Strip)
open Reference (coefficient)
variable {T δ w : ℝ} {G : ℕ → Grid T} {p : Space (q+1) → ℝ}
open Vista (normFactor clock)

theorem on_line (k : Fin (q+1)) (b : ℝ) (x : Space (q+1)) (hx : x k = 0) (t : ℝ) :
    input k b (t • x) = Shift.line k (Real.sqrt (base q)*b) x (coldScale q*t) := by
  funext i
  by_cases hi : i = k
  · simp [hi,input,Shift.line,hx,e]
  simp [input,Shift.line,hi,e,Ne.symm hi,mul_assoc]

theorem off_multiple (k : Fin (q+1)) (x : Space (q+1)) (t : ℝ) :
    Shift.off k (t • x) = t • Shift.off k x := by
  simp [Shift.off,smul_sub,smul_smul]

theorem shift_order (hu : Strip (q+1) T δ w) (k : Fin (q+1)) (x : Space (q+1))
    (hh : 0 ≤ h) :
    Moving.H (Moving.tangent k (2*(δ/scale T)) (input k (hotAt δ T k x)
      (coldAt δ T k x+h • Shift.off k (coefficient (q+1) T • x)))) ≤
    Moving.H (Moving.tangent k (2*(δ/scale T)) (initial k x T δ)) := by
  have hd := hu.dim
  have hf := (Vista.norm_bounds hd hu.time (Ioc_subset_Icc_self hu.range)).1
  have ht := Rectangle.positive hu.time
  have hc := Arch.clock_pos hd hu.time
  have hh₀ := coldScale_pos (show 0 < q by omega)
  have hn : 0 ≤ coefficient (q+1) T := by unfold coefficient; positivity
  have hl := (Hinge.relative_mem hu.time (Ioc_subset_Icc_self hu.range)).1
  rw [initial,coldAt,off_multiple,smul_smul,← add_smul,
    on_line _ _ _ (Shift.off_axis _ _),on_line _ _ _ (Shift.off_axis _ _)]
  exact Shift.line_order (by omega) (by positivity) (Shift.off_axis _ _) _
    (by positivity) (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg hh hn)) hh₀.le)

#print axioms shift_order

end ShadowLaw
end
end Landau.Sharp
