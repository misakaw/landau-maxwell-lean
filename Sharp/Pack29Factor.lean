module
public import Sharp.Pack29Check
public import Mathlib.Tactic.FieldSimp
@[expose] public section
namespace Landau.Sharp.Digits.Vector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def e₁ : Exponent := (1,0,0,0)
def e₂ : Exponent := (0,1,0,0)
def e₃ : Exponent := (0,0,1,0)
def e₄ : Exponent := (0,0,0,1)

namespace Value
def onePlus (c : Radix) (p : Exponent) := (num 1).add (basis c p)

theorem onePlus_ok (c : Radix) (u : Point) (p : Exponent) :
    Fits c u p (onePlus c p) (1+u.x^p.1*u.y^p.2.1*u.z^p.2.2.1*u.w^p.2.2.2) := by
  simpa only [Nat.cast_one,onePlus] using (fits_num c u p 1).add (fits_basis c u p)
end Value

/-- At a positive chart point each denominator is a natural number
times a product of powers of the four affine chart denominators. -/
def den (u : Point) (p : Exponent) (n : ℕ) :=
  (n:ℝ)*(1+u.x)^p.1*(1+u.y)^p.2.1*(1+u.z)^p.2.2.1*(1+u.w)^p.2.2.2

theorem den_mul (u : Point) (p q : Exponent) (m n : ℕ) :
    den u p m*den u q n = den u (p+q) (m*n) := by
  simp only [den,Nat.cast_mul,Prod.fst_add,Prod.snd_add,pow_add]
  ring

def factor (c : Radix) (p : Exponent) (n : ℕ) : Value :=
  ((((Value.num n).mul ((Value.onePlus c e₁).power p.1)).mul
    ((Value.onePlus c e₂).power p.2.1)).mul ((Value.onePlus c e₃).power p.2.2.1)).mul
    ((Value.onePlus c e₄).power p.2.2.2)

theorem fits_factor (c : Radix) (u : Point) (p : Exponent) (n : ℕ) :
    Value.Fits c u p (factor c p n) (den u p n) := by
  have h₁ := Value.onePlus_ok c u e₁
  have h₂ := Value.onePlus_ok c u e₂
  have h₃ := Value.onePlus_ok c u e₃
  have h₄ := Value.onePlus_ok c u e₄
  have he := ((((Value.fits_num c u (0,0,0,0) n).mul (h₁.power p.1)).mul
    (h₂.power p.2.1)).mul (h₃.power p.2.2.1)).mul (h₄.power p.2.2.2)
  rcases p with ⟨i,j,k,l⟩
  simpa only [factor,den,e₁,e₂,e₃,e₄,Value.timesN,Prod.mk_add_mk,Nat.one_mul,Nat.zero_mul,
    Nat.zero_add,Nat.add_zero,pow_one,pow_zero,mul_one,one_mul] using he

#print axioms fits_factor

end
end Landau.Sharp.Digits.Vector
