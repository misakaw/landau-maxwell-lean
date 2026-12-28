module
public import Sharp.Digits28Code
@[expose] public section
namespace Landau.Sharp.Digits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

structure Signed where
  pos : Code
  neg : Code

namespace Signed

def num (a : ℕ) : Signed := ⟨Code.num a,Code.num 0⟩
def u (c : Config) : Signed := ⟨⟨1,c.base⟩,Code.num 0⟩
def v (c : Config) : Signed := ⟨⟨1,c.base^c.span⟩,Code.num 0⟩

def flip (A : Signed) : Signed := ⟨A.neg,A.pos⟩
def add (A B : Signed) : Signed := ⟨A.pos.add B.pos,A.neg.add B.neg⟩
def mul (A B : Signed) : Signed :=
  ⟨(A.pos.mul B.pos).add (A.neg.mul B.neg),(A.pos.mul B.neg).add (A.neg.mul B.pos)⟩
def pow (A : Signed) : ℕ → Signed
  | 0 => num 1
  | n+1 => (A.pow n).mul A

variable {c : Config} {x y a b : ℝ} {i j : ℕ} {A B : Signed}

def Fits (c : Config) (x y : ℝ) (i : ℕ) (A : Signed) (a : ℝ) : Prop :=
  ∃ s t, Code.Fits c x y i A.pos s ∧ Code.Fits c x y i A.neg t ∧ a = s-t

theorem fits_num (c : Config) (x y : ℝ) (i n : ℕ) : Fits c x y i (num n) n :=
  ⟨_,_,Code.fits_num c x y i n,Code.fits_num c x y i 0,by simp⟩

theorem fits_u (c : Config) (x y : ℝ) : Fits c x y 1 (u c) x :=
  ⟨_,_,Code.fits_first c x y,Code.fits_num c x y 1 0,by simp⟩

theorem fits_v (c : Config) (x y : ℝ) : Fits c x y 0 (v c) y :=
  ⟨_,_,Code.fits_second c x y,Code.fits_num c x y 0 0,by simp⟩

theorem Fits.grow (h : Fits c x y i A a) (he : i ≤ j) : Fits c x y j A a := by
  obtain ⟨s,t,hs,ht,hv⟩ := h
  exact ⟨s,t,hs.grow he,ht.grow he,hv⟩

theorem Fits.flip (h : Fits c x y i A a) : Fits c x y i A.flip (-a) := by
  obtain ⟨s,t,hs,ht,rfl⟩ := h
  exact ⟨t,s,ht,hs,by ring⟩

theorem Fits.add (h : Fits c x y i A a) (k : Fits c x y i B b) :
    Fits c x y i (A.add B) (a+b) := by
  obtain ⟨s,t,hs,ht,rfl⟩ := h
  obtain ⟨u,v,hu,hv,rfl⟩ := k
  exact ⟨_,_,hs.add hu,ht.add hv,by ring⟩

theorem Fits.mul (h : Fits c x y i A a) (k : Fits c x y j B b) :
    Fits c x y (i+j) (A.mul B) (a*b) := by
  obtain ⟨s,t,hs,ht,rfl⟩ := h
  obtain ⟨u,v,hu,hv,rfl⟩ := k
  exact ⟨_,_,(hs.mul hu).add (ht.mul hv),(hs.mul hv).add (ht.mul hu),by ring⟩

theorem Fits.pow (h : Fits c x y i A a) (n : ℕ) : Fits c x y (i*n) (A.pow n) (a^n) := by
  induction n with
  | zero =>
    simpa only [Nat.cast_one,pow_zero,Signed.pow] using fits_num c x y (i*0) 1
  | succ n ih =>
    rw [Signed.pow,pow_succ,Nat.mul_succ]
    exact ih.mul h

theorem Fits.nonneg (h : Fits c x y i A a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    {n : ℕ} (hn : Code.Accepts c n i A.neg A.pos = true) : 0 ≤ a := by
  obtain ⟨s,t,hs,ht,rfl⟩ := h
  exact sub_nonneg.mpr (ht.sound hs hx hy hn)

end Signed

#print axioms Signed.Fits.nonneg

end
end Landau.Sharp.Digits
