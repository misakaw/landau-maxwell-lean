module
public import Sharp.Crate29Scan
@[expose] public section
namespace Landau.Sharp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Crate

open Digits
variable {c : Config} {a d u v w x y z : ℝ} {i j n b m : ℕ} {A B : Signed}

def score (c : Config) (n : ℕ) (A : Signed) :=
  mass c.base n A.pos.value A.neg.value

def good (c : Config) (n i m : ℕ) (A : Signed) : Bool :=
  decide (i < c.span) && decide (A.pos.n < c.base) && decide (A.neg.n < c.base) &&
    scan c.base n (c.span*m) A.pos.value A.neg.value

theorem key_bound (hx : |x| ≤ 1) (hy : 0 ≤ y) (hy₁ : y ≤ 1) (hs : 0 < b)
    (hi : b*m ≤ i) : |atKey x y b i| ≤ y^m := by
  have h : m ≤ i/b := (Nat.le_div_iff_mul_le hs).mpr (by rwa [mul_comm])
  rw [atKey,abs_mul,abs_pow,abs_pow,abs_of_nonneg hy]
  have hv := pow_le_one₀ (abs_nonneg _) hx (n:=i%b)
  exact (mul_le_of_le_one_left (by positivity) hv).trans (pow_le_pow_of_le_one hy hy₁ h)

theorem high (h : Signed.Fits c x y i A a) (hx : |x| ≤ 1)
    (hy : 0 ≤ y) (hy₁ : y ≤ 1) (hc : good c n i m A) :
    |a| ≤ (score c n A:ℝ)*y^m := by
  obtain ⟨s,t,⟨L,hl,h₁,h₂,h₃⟩,⟨R,hr,h₄,h₅,h₆⟩,rfl⟩ := h
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,h₁,h₂,h₄,h₅,← pack_key] at hc
  obtain ⟨⟨⟨hq,hn⟩,hn'⟩,hv⟩ := hc
  rw [h₃,h₆,← read_key x y hq hl,← read_key x y hq hr,score,h₂,h₅,
    ← pack_key,← pack_key]
  exact scan_bound (by simpa using hn) (by simpa using hn') hv
    (fun _ hi => key_bound hx hy hy₁ (by omega) hi)

theorem full (h : Signed.Fits c x y i A a) (hx : |x| ≤ 1)
    (hy : 0 ≤ y) (hy₁ : y ≤ 1) (hc : good c n i 0 A) :
    |a| ≤ score c n A := by
  simpa only [pow_zero,mul_one] using high h hx hy hy₁ hc

#print axioms full
#print axioms high

end Crate
end
end Landau.Sharp
