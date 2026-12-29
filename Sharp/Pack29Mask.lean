module
public import Sharp.Digits28Peel
@[expose] public section
namespace Landau.Sharp.Digits.Vector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

/-- A guard bit at the top of every digit. The geometric sum is
evaluated by a single division even for a long coefficient array. -/
def base (k : ℕ) := 2^(k+1)

def mask (k n : ℕ) := 2^k*((base k^n-1)/(base k-1))

theorem base_eq (k : ℕ) : base k = 2*2^k := by
  rw [base,pow_succ,mul_comm]

theorem base_large (k : ℕ) : 1 < base k := by
  rw [base_eq]
  have : 0 < 2^k := by positivity
  omega

theorem mask_step (k n : ℕ) : mask k (n+1) = 2^k+base k*mask k n := by
  have hb := base_large k
  have geom (i : ℕ) : ∃ z, base k^i = 1+(base k-1)*z := by
    induction i with
    | zero => exact ⟨0,by simp⟩
    | succ i ih =>
      obtain ⟨z,hz⟩ := ih
      refine ⟨1+base k*z,?_⟩
      rw [pow_succ,hz,mul_add (base k-1),mul_one,← add_assoc,
        Nat.add_sub_of_le hb.le]
      ring
  obtain ⟨z,hz⟩ := geom n
  have hy : base k^(n+1) = 1+(base k-1)*(1+base k*z) := by
    rw [pow_succ,hz,mul_add (base k-1),mul_one,← add_assoc,
      Nat.add_sub_of_le hb.le]
    ring
  unfold mask
  rw [hy,hz,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,
    Nat.mul_div_cancel_left _ (by omega : 0 < base k-1),
    Nat.mul_div_cancel_left _ (by omega : 0 < base k-1)]
  ring

theorem guard_step {k n z : ℕ} (hg : z &&& mask k (n+1) = mask k (n+1)) :
    2^k ≤ z % base k ∧ z/base k &&& mask k n = mask k n := by
  have h₀ : 2^k < base k := by
    rw [base_eq]
    have : 0 < 2^k := by positivity
    omega
  have hm : mask k (n+1) % base k = 2^k := by
    rw [mask_step,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h₀]
  have hn : mask k (n+1) / base k = mask k n := by
    rw [mask_step,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt h₀,zero_add]
  constructor
  · have hc := congrArg (fun x => x % base k) hg
    change (z &&& mask k (n+1)) % base k = mask k (n+1) % base k at hc
    rw [show (z &&& mask k (n+1)) % base k =
        z%base k &&& (mask k (n+1)%base k) from Nat.and_mod_two_pow,hm] at hc
    have hd := congrArg (fun x => Nat.testBit x k) hc
    by_contra! h
    simp [Nat.testBit_lt_two_pow h] at hd
  rw [← hn,← show (z &&& mask k (n+1)) / base k =
        z/base k &&& (mask k (n+1)/base k) from Nat.and_div_two_pow,hg]

#print axioms guard_step

end
end Landau.Sharp.Digits.Vector
