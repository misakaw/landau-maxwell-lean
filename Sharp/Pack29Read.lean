module
public import Sharp.Pack29Mask
@[expose] public section
namespace Landau.Sharp.Digits.Vector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

theorem check_same {p b n : ℕ} (hb : 1 < b) (hp : p < n) : check b n p p = true := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    by_cases hz : p = 0
    · subst p
      have hi (m : ℕ) : check b m 0 0 = true := by
        induction m with
        | zero => rfl
        | succ m h => simp [check,h]
      exact hi _
    have hh := Nat.div_lt_self (by omega : 0 < p) hb
    simp only [check,le_refl,decide_true,Bool.true_and]
    exact ih (by omega)

theorem comparison_step {B h x y z a b c : ℕ} (hB : B = 2*h)
    (hx : x < h) (hy : y < h) (hz : h ≤ z) (hz' : z < B)
    (he : (x+B*a)+(z+B*c) = h+B*b+y) :
    x ≤ y ∧ a+c = b := by
  have hh : x+z < h+B := by omega
  have hr : h+y < B := by omega
  have ho : h ≤ x+z := by omega
  have hl : a+c = b := by
    rcases lt_trichotomy (a+c) b with hl|hl|hl
    · have ht := Nat.mul_le_mul_left B (show a+c+1 ≤ b by omega)
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at ht
      omega
    · exact hl
    have ht := Nat.mul_le_mul_left B (show b+1 ≤ a+c by omega)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_add] at ht
    omega
  have hi := congrArg (B*·) hl
  rw [Nat.mul_add] at hi
  omega

theorem read_guard {k n z : ℕ} {L R : List ℕ}
    (hl : L.length < 2^k) (hr : R.length < 2^k)
    (he : pack (base k) L + z = mask k n + pack (base k) R)
    (hz : z < base k^n) (hg : z &&& mask k n = mask k n)
    {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) :
    readAt f L ≤ readAt f R := by
  induction n generalizing z L R f with
  | zero =>
    have h₀ : z = 0 := by simpa only [pow_zero,Nat.lt_one_iff] using hz
    rw [h₀,add_zero,show mask k 0 = 0 by simp [mask],zero_add] at he
    refine read_le (b:=base k) (n:=pack (base k) R+1) ?_ ?_ ?_ hf
    · rw [base_eq];omega
    · rw [base_eq];omega
    rw [he]
    exact check_same (base_large k) (by omega)
  | succ n ih =>
    obtain ⟨ht,hg'⟩ := guard_step hg
    have hp := base_large k
    have hL : zeros L < 2^k := by have := lengths L;omega
    have hR : zeros R < 2^k := by have := lengths R;omega
    have ha : zeros L+base k*pack (base k) (peel L)+(z%base k+base k*(z/base k)) =
        2^k+base k*(mask k n+pack (base k) (peel R))+zeros R := by
      rw [Nat.mod_add_div,← step_pack,he,mask_step,Nat.mul_add]
      rw [step_pack (base k) R]
      omega
    obtain ⟨hh,hq⟩ := comparison_step (base_eq k) hL hR ht
      (Nat.mod_lt z (by omega)) ha
    rw [step_read f L,step_read f R]
    refine add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (hf 0))
      (ih ?_ ?_ hq ?_ hg' (fun i => hf (i+1)))
    · have := lengths L
      omega
    · have := lengths R
      omega
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < base k)).mpr (by rwa [← pow_succ])

#print axioms read_guard

end
end Landau.Sharp.Digits.Vector
