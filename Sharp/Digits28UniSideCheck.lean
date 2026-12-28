module
public import Sharp.Digits28UniSideData
@[expose] public section
namespace Landau.Sharp.Digits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Uni

namespace Side
set_option maxRecDepth 6000
set_option maxHeartbeats 16000000

theorem starts (k : Key) : data.sol 1 k = (initial k : ℝ) := by
  have hu : start (data.powers k) = initial k * (data.den : ℤ) := by
    cases k <;> rfl
  rw [Table.sol,eval_one,hu,Int.cast_mul,Int.cast_natCast,
    mul_div_cancel_right₀ _ (by exact_mod_cast (by decide : data.den ≠ 0))]

set_option maxHeartbeats 40000000 in
theorem checks (k : Key) : data.check (2^112) k = true := by
  cases k <;> rfl

theorem equations (q : ℝ) (k : Key) :
    data.slope q k = data.system q (data.sol q) k :=
  data.certified (by decide) (by decide) k (checks k) q

#print axioms starts
#print axioms checks
#print axioms equations

end Side

end Uni

end
end Landau.Sharp.Digits
