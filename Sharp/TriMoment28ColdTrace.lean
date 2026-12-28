module
public import Sharp.TriMoment28RawCosts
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

open Estimates (lower upper)
open scoped Matrix

def sideTr (P : TriGauss.Mat) := P 1 1 + P 2 2

theorem sideTr_lift (P : TriGauss.Mat) {s : ℝ} (hs : 0 ≤ s) :
    sideTr (liftCov s P) = s * sideTr P := by
  simp [sideTr,lift_apply,factorAt]
  linear_combination (P 1 1+P 2 2) * Real.sq_sqrt hs

theorem sideTr_chord (q : ℝ) (w : State) :
    2 * sideTr (rawChord q (sigma q w)) =
      (given q w).mid4 + (given q w).c 2 * (given q w).var 6 := by
  have he : (given q w).c 2 = 2 := by change ((2:ℕ):ℝ) = 2;norm_num
  have hv : (given q w).var 6 = w 6 := rfl
  rw [he,hv,Input.mid4,given_width]
  simp [sideTr,rawChord,sigma,mat,sym,given,realAt,Input.u,lower,upper]
  ring

theorem trace_price (hq : q ∈ Ico (1/2:ℝ) 1) (w : State) :
    (given q w).trace2 / (2*(lower q*upper q)) = sideTr (pen q w) := by
  have he (P : TriGauss.Mat) (a : ℝ) : sideTr (a • P) = a * sideTr P := by
    simp [sideTr,mul_add]
  rw [Input.trace2,← sideTr_chord,given_width,pen,chord,sideTr_lift _ (width_pos hq).le,he]
  ring

theorem trace_square_price (hq : q ∈ Ico (1/2:ℝ) 1) (w : State) :
    (given q w).trace4 / (4*((lower q*upper q)^2)) = sideTr (pen q w)^2 := by
  rw [← trace_price hq,Input.trace4,div_pow,mul_pow]
  ring

end Rotation

#print axioms Rotation.trace_price
#print axioms Rotation.trace_square_price

end
end Landau.Sharp.TriMoment
