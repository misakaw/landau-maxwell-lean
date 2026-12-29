module
public import Sharp.Pack29Factor
@[expose] public section
namespace Landau.Sharp.Digits.Vector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

structure Ratio where
  v : Value
  p : Exponent
  n : ℕ

namespace Ratio

def num (a : ℕ) : Ratio := ⟨Value.num a,(0,0,0,0),1⟩
def flip (A : Ratio) : Ratio := ⟨A.v.flip,A.p,A.n⟩
def mul (A B : Ratio) : Ratio := ⟨A.v.mul B.v,A.p+B.p,A.n*B.n⟩
def pow (A : Ratio) (m : ℕ) : Ratio := ⟨A.v.power m,Value.timesN A.p m,A.n^m⟩
def div (A : Ratio) (n : ℕ) : Ratio := ⟨A.v,A.p,A.n*n⟩

def Fits (c : Radix) (u : Point) (A : Ratio) (a : ℝ) : Prop :=
  0 < A.n ∧ Value.Fits c u A.p A.v (a*den u A.p A.n)

variable {c : Radix} {u : Point} {A B : Ratio} {a b : ℝ} {p : Exponent} {n : ℕ}

theorem fits_num (c : Radix) (u : Point) (m : ℕ) : Fits c u (num m) m := by
  refine ⟨Nat.zero_lt_one,?_⟩
  simpa [num,den] using Value.fits_num c u (0,0,0,0) m

theorem Fits.flip (h : Fits c u A a) : Fits c u A.flip (-a) := by
  refine ⟨h.1,?_⟩
  rw [neg_mul]
  exact h.2.flip

theorem Fits.mul (h : Fits c u A a) (k : Fits c u B b) :
    Fits c u (A.mul B) (a*b) := by
  refine ⟨Nat.mul_pos h.1 k.1,?_⟩
  have hv := h.2.mul k.2
  rw [show a*den u A.p A.n*(b*den u B.p B.n) =
      a*b*den u (A.p+B.p) (A.n*B.n) by rw [← den_mul];ring] at hv
  exact hv

theorem Fits.pow (h : Fits c u A a) (m : ℕ) : Fits c u (A.pow m) (a^m) := by
  refine ⟨Nat.pow_pos h.1,?_⟩
  have hv := h.2.power m
  rw [show (a*den u A.p A.n)^m = a^m*den u (Value.timesN A.p m) (A.n^m) by
      simp only [den,Value.timesN,pow_mul,Nat.cast_pow,mul_pow]] at hv
  exact hv

theorem Fits.div (h : Fits c u A a) (hn : 0 < n) : Fits c u (A.div n) (a/n) := by
  refine ⟨Nat.mul_pos h.1 hn,?_⟩
  simp only [Ratio.div]
  rw [show a/(n:ℝ)*den u A.p (A.n*n) = a*den u A.p A.n by
    simp only [den,Nat.cast_mul]
    field_simp]
  exact h.2

#print axioms Fits.pow
end Ratio

end
end Landau.Sharp.Digits.Vector
