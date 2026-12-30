module
public import Sharp.Market29Cov
public import Sharp.Market29Mean
public import Sharp.Splice29Cold
@[expose] public section
namespace Landau.Sharp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Market

open Quarry (Index Param Part bill meanParts covParts)
open Crate (Poly Quota Record config)
open Splice (ID)
variable {x y a b : ℝ} {z p : Param}

open Crate.Catalog (grid)
open Set
variable {j a₀ b₀ : ℝ} {hot cold : ID → ℝ}

/-- The constants 257/100, 51/100 and 111/100 are upper bounds
before restoring the covariance factor and the two outer weights. -/
theorem terminal (hx : |x| ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) (hj : 0 < j)
    (hp : Within p x) (hh : Approx (grid false) x y j hot) (hc : Approx (grid true) x y j cold)
    (ha : a₀*j ∈ Icc (0:ℝ) (103/100)) (hb : b₀*j ∈ Icc (0:ℝ) (1/8)) :
    a₀*bill p hot meanParts + b₀*bill p cold meanParts + bill p hot covParts/2 ≤ 2 := by
  have ha₀ : 0 ≤ a₀ := nonneg_of_mul_nonneg_left ha.1 hj
  have hb₀ : 0 ≤ b₀ := nonneg_of_mul_nonneg_left hb.1 hj
  have ha' := (le_abs_self _).trans (achieve hp hx hy hy' hj hh hot_check)
  have hb' := (le_abs_self _).trans (achieve hp hx hy hy' hj hc cold_check)
  have hm' := (le_abs_self _).trans (achieve hp hx hy hy' hj hh cov_check)
  norm_num [Quota.val,Quota.frac] at ha' hb' hm'
  linarith only [mul_le_mul_of_nonneg_left ha' ha₀,mul_le_mul_of_nonneg_left hb' hb₀,
    ha.2,hb.2,hm']

theorem projected (p : Param) (m : ID → ℝ) :
    bill p (Splice.project true m) meanParts = bill p m meanParts := by
  have hl : meanParts.all (fun e => Splice.live true e.axis) = true := by decide +kernel
  unfold bill
  refine congrArg List.sum (List.map_congr_left ?_)
  intro e he
  rw [Splice.project,ite_eq_left (List.all_eq_true.mp hl e he)]

#print axioms terminal
#print axioms projected

end Market
end
end Landau.Sharp
