module
public import Sharp.Crate29Quota
public import Sharp.Crate29Norm
public import Mathlib.Tactic.FieldSimp
@[expose] public section
namespace Landau.Sharp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Crate

open Digits

structure Poly where
  deg : ℕ
  enc : Signed
  den : ℕ
  pos : 0 < den

namespace Poly

def num (m : ℕ) : Poly := ⟨0,Signed.num m,1,Nat.zero_lt_one⟩
def X (c : Config) : Poly := ⟨1,Signed.u c,1,Nat.zero_lt_one⟩
def Y (c : Config) : Poly := ⟨0,Signed.v c,1,Nat.zero_lt_one⟩
def neg (p : Poly) : Poly := ⟨p.deg,p.enc.flip,p.den,p.pos⟩
def mul (p q : Poly) : Poly :=
  ⟨p.deg+q.deg,p.enc.mul q.enc,p.den*q.den,Nat.mul_pos p.pos q.pos⟩
def raise (p : Poly) (m : ℕ) : Signed := p.enc.mul (Signed.num (m/p.den))
def add (p q : Poly) : Poly :=
  let m := Nat.lcm p.den q.den
  ⟨max p.deg q.deg,(p.raise m).add (q.raise m),m,Nat.lcm_pos p.pos q.pos⟩
def scale (u : Quota) (p : Poly) : Poly :=
  ⟨p.deg,p.enc.mul (Signed.num u.num),p.den*u.den,Nat.mul_pos p.pos u.pos⟩

instance (n : ℕ) : OfNat Poly n := ⟨num n⟩
instance : Add Poly := ⟨add⟩
instance : Mul Poly := ⟨mul⟩
instance : Neg Poly := ⟨neg⟩
instance : Sub Poly := ⟨fun p q => p + -q⟩

def Holds (c : Config) (x y : ℝ) (p : Poly) (a : ℝ) :=
  Signed.Fits c x y p.deg p.enc (a*p.den)

variable {c : Config} {x y a b : ℝ} {p q : Poly}

theorem holds_num (c : Config) (x y : ℝ) (m : ℕ) : Holds c x y (num m) m := by
  simpa only [Holds,num,Nat.cast_one,mul_one] using Signed.fits_num c x y 0 m

theorem holds_zero (c : Config) (x y : ℝ) : Holds c x y 0 0 := by
  simpa using! holds_num c x y 0

theorem holds_one (c : Config) (x y : ℝ) : Holds c x y 1 1 := by
  simpa using! holds_num c x y 1

theorem holds_X (c : Config) (x y : ℝ) : Holds c x y (X c) x := by
  simpa only [Holds,X,Nat.cast_one,mul_one] using Signed.fits_u c x y

theorem holds_Y (c : Config) (x y : ℝ) : Holds c x y (Y c) y := by
  simpa only [Holds,Y,Nat.cast_one,mul_one] using Signed.fits_v c x y

theorem Holds.neg (h : Holds c x y p a) : Holds c x y (-p) (-a) := by
  unfold Holds at *
  rw [neg_mul]
  exact h.flip

theorem Holds.mul (h : Holds c x y p a) (k : Holds c x y q b) :
    Holds c x y (p*q) (a*b) := by
  unfold Holds at *
  have hv := h.mul k
  rw [show a*p.den*(b*q.den) = a*b*((p.den*q.den:ℕ):ℝ) by rw [Nat.cast_mul]; ring] at hv
  exact hv

theorem Holds.raise (h : Holds c x y p a) {m : ℕ} (hm : p.den ∣ m) :
    Signed.Fits c x y p.deg (p.raise m) (a*m) := by
  unfold Holds at h
  have hv := h.mul (Signed.fits_num c x y 0 (m/p.den))
  rw [add_zero,mul_assoc,← Nat.cast_mul,Nat.mul_div_cancel' hm] at hv
  exact hv

theorem Holds.add (h : Holds c x y p a) (k : Holds c x y q b) :
    Holds c x y (p+q) (a+b) := by
  unfold Holds
  rw [add_mul]
  exact ((h.raise (Nat.dvd_lcm_left _ q.den)).grow (le_max_left _ q.deg)).add
    ((k.raise (Nat.dvd_lcm_right p.den _)).grow (le_max_right p.deg _))

theorem Holds.sub (h : Holds c x y p a) (k : Holds c x y q b) :
    Holds c x y (p-q) (a-b) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem Holds.scale (h : Holds c x y p a) (s : Quota) :
    Holds c x y (Poly.scale s p) (s.val*a) := by
  unfold Holds at *
  have hv := h.mul (Signed.fits_num c x y 0 s.num)
  rw [add_zero,show a*p.den*(s.num:ℝ) = s.val*a*((p.den*s.den:ℕ):ℝ) by
    rw [Nat.cast_mul,Quota.val]; have := s.den_pos; field_simp] at hv
  exact hv

#print axioms Holds.add
#print axioms Holds.scale
end Poly

end Crate
end
end Landau.Sharp
