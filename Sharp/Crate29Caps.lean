module
public import Sharp.Crate29Poly
@[expose] public section
namespace Landau.Sharp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Crate

open Digits
namespace Poly
variable {c : Config} {x y a : ℝ} {p : Poly} {n m : ℕ}

def check (c : Config) (n m : ℕ) (p : Poly) := good c (c.span*n) p.deg m p.enc
def size (c : Config) (n : ℕ) (p : Poly) : Quota :=
  ⟨score c (c.span*n) p.enc,p.den,p.pos⟩

theorem Holds.bound (h : Holds c x y p a) (hx : |x| ≤ 1) (hy : 0 ≤ y) (hy₁ : y ≤ 1)
    (hc : p.check c n m) : |a| ≤ (p.size c n).val*y^m := by
  have hn : 0 < (p.den:ℝ) := by exact_mod_cast p.pos
  have H := high h hx hy hy₁ hc
  rw [abs_mul,abs_of_pos hn] at H
  rw [Quota.val,size,div_mul_eq_mul_div]
  exact (le_div_iff₀ hn).mpr H

theorem Holds.top (h : Holds c x y p a) (hx : |x| ≤ 1) (hy : 0 ≤ y) (hy₁ : y ≤ 1)
    (hc : p.check c n 0) : |a| ≤ (p.size c n).val := by
  simpa only [pow_zero,mul_one] using h.bound hx hy hy₁ hc

def numZ (z : ℤ) := num z.toNat - num (-z).toNat

theorem holds_numZ (c : Config) (x y : ℝ) (z : ℤ) :
    Holds c x y (numZ z) z := by
  have h := (holds_num c x y z.toNat).sub (holds_num c x y (-z).toNat)
  rw [show (z.toNat:ℝ)-((-z).toNat:ℝ) = (z:ℝ) by
    exact_mod_cast (by omega : (z.toNat:ℤ)-((-z).toNat:ℤ) = z)] at h
  exact h

#print axioms Holds.bound
end Poly

end Crate
end
end Landau.Sharp
