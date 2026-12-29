module
public import Sharp.Digits28Signed
@[expose] public section
namespace Landau.Sharp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Crate

structure Quota where
  num : ℕ
  den : ℕ
  pos : 0 < den

namespace Quota
def val (a : Quota) : ℝ := (a.num:ℝ)/a.den
def unit (k : ℕ) : Quota := ⟨k,1,Nat.zero_lt_one⟩
def frac (k n : ℕ) : Quota := ⟨k,max 1 n,Nat.zero_lt_one.trans_le (le_max_left _ _)⟩
def sum (a b : Quota) : Quota :=
  let h := Nat.lcm a.den b.den
  ⟨a.num*(h/a.den)+b.num*(h/b.den),h,Nat.lcm_pos a.pos b.pos⟩
def times (a b : Quota) : Quota :=
  ⟨a.num*b.num,a.den*b.den,Nat.mul_pos a.pos b.pos⟩
instance (n : ℕ) : OfNat Quota n := ⟨unit n⟩
instance : Add Quota := ⟨sum⟩
instance : Mul Quota := ⟨times⟩
def lt (a b : Quota) := decide (a.num*b.den < b.num*a.den)
def le (a b : Quota) := decide (a.num*b.den ≤ b.num*a.den)

theorem den_pos (a : Quota) : 0 < (a.den:ℝ) := by exact_mod_cast a.pos

theorem nonneg (a : Quota) : 0 ≤ a.val := by unfold val; positivity
theorem val_unit (n : ℕ) : (unit n).val = n := by simp [unit,val]
theorem val_zero : val 0 = 0 := by simpa using! val_unit 0
theorem val_one : val 1 = 1 := by simpa using! val_unit 1
theorem val_frac (k : ℕ) {n : ℕ} (h : 0 < n) : (frac k n).val = (k:ℝ)/n := by
  simp only [val,frac,max_eq_right (show 1 ≤ n by omega)]

theorem lift (a : Quota) {h : ℕ} (hd : a.den ∣ h) :
    ((a.num * (h/a.den) : ℕ):ℝ) = a.val * (h:ℝ) := by
  have he : (a.den:ℝ) * ((h/a.den:ℕ):ℝ) = h := by exact_mod_cast Nat.mul_div_cancel' hd
  rw [Nat.cast_mul,val,← he,← mul_assoc,div_mul_cancel₀ _ a.den_pos.ne']

theorem val_add (a b : Quota) : val (a+b) = val a + val b := by
  change val (sum a b) = _
  apply (div_eq_iff (sum a b).den_pos.ne').mpr
  dsimp only [sum]
  rw [Nat.cast_add,lift a (Nat.dvd_lcm_left _ _),lift b (Nat.dvd_lcm_right _ _),add_mul]

theorem val_mul (a b : Quota) : val (a*b) = val a*val b := by
  change val (times a b) = _
  rw [val,val,val,times]
  simp only [Nat.cast_mul,div_mul_div_comm]

theorem of_le {a b : Quota} (h : le a b) : a.val ≤ b.val := by
  apply (div_le_div_iff₀ a.den_pos b.den_pos).mpr
  exact_mod_cast of_decide_eq_true h

theorem of_lt {a b : Quota} (h : lt a b) : a.val < b.val := by
  apply (div_lt_div_iff₀ a.den_pos b.den_pos).mpr
  exact_mod_cast of_decide_eq_true h

#print axioms val_add
#print axioms of_lt
end Quota

end Crate
end
end Landau.Sharp
