module
public import Sharp.Quarry29Split
public import Sharp.Quarry29Head
public import Sharp.Quarry29Middle
public import Sharp.Quarry29Cycle
public import Sharp.Quarry29Tail
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Quarry
variable {d : ℕ}

open Sill (State)
open Matrix (trace)
open scoped Matrix BigOperators
variable {q : ℕ} (p : Param) (x : State q)

theorem sum_cov [NeZero q] (a : ℝ) :
    total (pk p x) (pg p x) (pv p x) (pw p x) (pa p x) (pt p x) =
      bill p (read a x) covParts := by
  simp only [total,covParts,bill_append,← part0,← part1,← part2,← part3,← part4,
    ← part5,← part6]

theorem matrix_cov [NeZero q] (a : ℝ) (o : Fin (q+1)) :
    let R := SingleAxis.block o (pg p x) (pw p x) (arr (pt p x))
    let K := SingleAxis.block o (pk p x) (pv p x) (arr (pa p x))
    trace (R*K*R*K)/2 = bill p (read a x) covParts/2 := by
  dsimp only
  rw [block_trace _ _ _ _ _ _ _ (symmA p x) (symmT p x),sum_cov p x a]

theorem matrix_mean [NeZero q] (a c : ℝ) (o : Fin (q+1)) :
    let K := SingleAxis.block o (pk p x) (pv p x) (arr (pa p x))
    let Z := SingleAxis.join o (c*pz p x) (c • pj p x)
    Keel.sq K Z = c^2 * bill p (read a x) meanParts := by
  dsimp only
  rw [block_sq,← part7 p x a]
  simp only [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

#print axioms matrix_cov
#print axioms matrix_mean

end Quarry
end
end Landau.Sharp
