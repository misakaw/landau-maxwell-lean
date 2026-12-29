module
public import Sharp.Branch29Mesh
public import Sharp.Branch29Kick
public import Mathlib.Algebra.Order.BigOperators.Expect
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Branch
variable {d : ℕ}

open scoped BigOperators
open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open March (Readout Grid)
open Stage Roll
variable {T r c h : ℝ} {x z : Space d} {k : Fin d} {i n : ℕ}
  {M : ℝ → Space d} {f : Space d → ℝ}

namespace Mesh

variable (m : Mesh d T) (k : Fin d) (x : Space d)

theorem variance (hd : 2 ≤ d) (hi : i ≤ m.grid.size) :
    m.avg k x i (fun p => p.2^2) = 2*m.grid.time i*Hot.transverse k x := by
  let _ : Nonempty (Fin d) := ⟨k⟩
  induction i with
  | zero => simp [avg_zero,beginAt,m.grid.first]
  | succ i ih =>
    have hv := ih (Nat.le_of_succ_le hi)
    have hh := m.grid.nonneg (show i < m.grid.size from hi)
    rw [m.avg_next k x hi]
    change m.avg k x i (fun p => 𝔼 u : Draw d,
      (p.2+stepSignal k x (m.grid.dt i) u.2)^2) = _
    simp only [avg,signal_add_sq hd k x hh,Finset.expect_add_distrib,Fintype.expect_const] at hv ⊢
    rw [hv,← m.grid.shift i]
    ring

theorem moment₄ (hd : 2 ≤ d) (hi : i ≤ m.grid.size) :
    m.avg k x i (fun p => p.2^4) ≤ 3*(2*m.grid.time i*Hot.transverse k x)^2 := by
  let _ : Nonempty (Fin d) := ⟨k⟩
  induction i with
  | zero => simp [avg_zero,beginAt,m.grid.first]
  | succ i ih =>
    have hv := m.variance k x hd (Nat.le_of_succ_le hi)
    have ht := ih (Nat.le_of_succ_le hi)
    have hh := m.grid.nonneg (show i < m.grid.size from hi)
    rw [m.avg_next k x hi]
    let v := 2*m.grid.dt i*Hot.transverse k x
    refine le_trans (b:=m.avg k x i (fun p => p.2^4 + 6*v*p.2^2 + 3*v^2))
      (Finset.expect_le_expect (fun w _ => signal_add_fourth hd k x hh (m.path k x w i).2)) ?_
    unfold avg at ht hv ⊢
    rw [Finset.expect_add_distrib,Finset.expect_add_distrib,← Finset.mul_expect,
      Fintype.expect_const,hv,← m.grid.shift i]
    unfold v
    linarith only [ht]

def momentCap (T : ℝ) (k : Fin d) (x : Space d) := 2*T*|Hot.transverse k x| + 1

theorem mean_absolute (hd : 2 ≤ d) (hi : i ≤ m.grid.size) :
    m.avg k x i (fun p => |p.2|) ≤ momentCap T k x := by
  let _ : Nonempty (Fin d) := ⟨k⟩
  have h := m.variance k x hd hi
  have ht := m.grid.mem hi
  refine le_trans (b:=m.avg k x i (fun p => p.2^2 + 1))
    (Finset.expect_le_expect fun w _ => ?_) ?_
  · change |(m.path k x w i).2| ≤ (m.path k x w i).2^2 + 1
    rw [abs_le]
    constructor <;> nlinarith only [sq_nonneg ((m.path k x w i).2+1),
      sq_nonneg ((m.path k x w i).2-1),sq_nonneg ((m.path k x w i).2)]
  unfold avg at h ⊢
  rw [Finset.expect_add_distrib,Fintype.expect_const,h]
  unfold momentCap
  apply add_le_add _ le_rfl
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg zero_le_two ht.1)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 zero_le_two) (abs_nonneg _))

end Mesh

#print axioms Mesh.variance
#print axioms Mesh.moment₄
#print axioms Mesh.mean_absolute

end Branch
end
end Landau.Sharp
