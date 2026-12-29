module
public import Sharp.Turn29FrameVectorContract
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Turn

namespace Frame
variable {d : ℕ}
open Center

private theorem scalar_bound {r c A B D E : ℝ} (hr : 0 < r)
    (h : (r*c)^2 ≤ r*(D*B^2+A*r)*E) : c^2 ≤ (A+D*B^2/r)*E := by
  field_simp
  apply (mul_le_mul_iff_right₀ hr).mp
  linarith only [h]

theorem test_sq (hd : 2 ≤ d) {f : Scalar d} (z x : Space d) (i j : Fin d) :
    (z i * axis f x j-z j*axis f x i)^2 ≤ factor z x i j * area f x := by
  have hn : 0 ≤ factor z x i j * area f x :=
    mul_nonneg (factor_pos hd z x i j) (area_pos f x)
  by_cases hij : i = j
  · subst j
    rw [sub_self,zero_pow (by decide : 2 ≠ 0)]
    exact hn
  let v := inputDir z i j
  have hv (g : Space d) : dot v g = z i*g j-z j*g i := input_linear z g i j
  have hs : dot v v = (z i)^2+(z j)^2 := by
    rw [hv]
    simp only [v,inputDir,ite_true,ite_eq_right hij,ite_eq_right (Ne.symm hij)]
    ring
  let r := ∑ l, (x l)^2
  have hx : dot x x = r := by simp only [r,dot,sq]
  rcases (show 0 ≤ r from Finset.sum_nonneg fun _ _ => sq_nonneg _).eq_or_lt with h|h
  · have hz (a : Fin d) : x a = 0 := by
      have ha : (x a)^2 ≤ r :=
        Finset.single_le_sum (f:=fun l => (x l)^2) (fun l _ => sq_nonneg _) (Finset.mem_univ a)
      exact sq_eq_zero_iff.mp (le_antisymm (ha.trans h.ge) (sq_nonneg _))
    have he (a : Fin d) : axis f x a = 0 := by simp [axis,rot,hz]
    simpa only [he,mul_zero,sub_zero,zero_pow (by decide : 2 ≠ 0)] using hn
  have hb := arm_bound x v f
  rw [hx,hs,hv,hv] at hb
  have hq : (d:ℝ)-2 = order d-1 := by unfold order;ring
  rw [hq] at hb
  exact scalar_bound h hb

#print axioms test_sq

end Frame
end Turn
end Dual
end
end Landau.Sharp
