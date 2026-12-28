module
public import Sharp.Digits28Signed
public import Mathlib.Tactic.FieldSimp
@[expose] public section
namespace Landau.Sharp.Digits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- Common denominators have form n (1+x)^i (1+y)^j. -/
structure Form where
  data : Signed
  i : ℕ
  j : ℕ
  n : ℕ

namespace Form

def num (r : ℕ) : Form := ⟨Signed.num r,0,0,1⟩
def flip (A : Form) : Form := ⟨A.data.flip,A.i,A.j,A.n⟩
def mul (A B : Form) : Form := ⟨A.data.mul B.data,A.i+B.i,A.j+B.j,A.n*B.n⟩
def pow (A : Form) (m : ℕ) : Form := ⟨A.data.pow m,A.i*m,A.j*m,A.n^m⟩
def div (A : Form) (m : ℕ) : Form := ⟨A.data,A.i,A.j,A.n*m⟩

def factor (c : Config) (i j n : ℕ) : Signed :=
  ((Signed.num n).mul (((Signed.num 1).add (Signed.u c)).pow i)).mul
    (((Signed.num 1).add (Signed.v c)).pow j)

def align (A : Form) (c : Config) (i j n : ℕ) : Signed :=
  A.data.mul (factor c (i-A.i) (j-A.j) (n/A.n))

def add (c : Config) (A B : Form) : Form :=
  let i := max A.i B.i
  let j := max A.j B.j
  let n := Nat.lcm A.n B.n
  ⟨(A.align c i j n).add (B.align c i j n),i,j,n⟩

def den (x y : ℝ) (i j n : ℕ) := (n:ℝ)*(1+x)^i*(1+y)^j

def Fits (c : Config) (x y : ℝ) (A : Form) (a : ℝ) : Prop :=
  0 < A.n ∧ Signed.Fits c x y A.i A.data (a*den x y A.i A.j A.n)

variable {c : Config} {x y a b : ℝ} {A B : Form} {i j n : ℕ}

theorem fits_num (c : Config) (x y : ℝ) (u : ℕ) : Fits c x y (num u) u := by
  refine ⟨Nat.zero_lt_one,?_⟩
  simpa [num,den] using Signed.fits_num c x y 0 u

theorem Fits.flip (h : Fits c x y A a) : Fits c x y A.flip (-a) := by
  refine ⟨h.1,?_⟩
  rw [neg_mul]
  exact h.2.flip

theorem Fits.mul (h : Fits c x y A a) (k : Fits c x y B b) :
    Fits c x y (A.mul B) (a*b) := by
  refine ⟨Nat.mul_pos h.1 k.1,?_⟩
  have hv := h.2.mul k.2
  rw [show a*den x y A.i A.j A.n*(b*den x y B.i B.j B.n) =
    a*b*den x y (A.i+B.i) (A.j+B.j) (A.n*B.n) by
      simp only [den,pow_add,Nat.cast_mul];ring] at hv
  exact hv

theorem Fits.pow (h : Fits c x y A a) (m : ℕ) : Fits c x y (A.pow m) (a^m) := by
  refine ⟨Nat.pow_pos h.1,?_⟩
  have hv := h.2.pow m
  rw [show (a*den x y A.i A.j A.n)^m =
    a^m*den x y (A.i*m) (A.j*m) (A.n^m) by
      simp only [den,pow_mul,Nat.cast_pow,mul_pow]] at hv
  exact hv

theorem Fits.div (h : Fits c x y A a) (hm : 0 < n) : Fits c x y (A.div n) (a/n) := by
  refine ⟨Nat.mul_pos h.1 hm,?_⟩
  simp only [Form.div]
  rw [show a/(n:ℝ)*den x y A.i A.j (A.n*n) = a*den x y A.i A.j A.n by
    simp only [den,Nat.cast_mul]
    field_simp]
  exact h.2

theorem fits_factor (c : Config) (x y : ℝ) (i j n : ℕ) :
    Signed.Fits c x y i (factor c i j n) (den x y i j n) := by
  have hu := (Signed.fits_num c x y 1 1).add (Signed.fits_u c x y)
  have hv := (Signed.fits_num c x y 0 1).add (Signed.fits_v c x y)
  simpa only [den,factor,Nat.one_mul,Nat.zero_mul,Nat.zero_add,Nat.add_zero,Nat.cast_one]
    using ((Signed.fits_num c x y 0 n).mul (hu.pow i)).mul (hv.pow j)

theorem Fits.align (h : Fits c x y A a) (hi : A.i ≤ i) (hj : A.j ≤ j) (hn : A.n ∣ n) :
    Signed.Fits c x y i (A.align c i j n) (a*den x y i j n) := by
  have hv := h.2.mul (fits_factor c x y (i-A.i) (j-A.j) (n/A.n))
  have he : den x y A.i A.j A.n*den x y (i-A.i) (j-A.j) (n/A.n) = den x y i j n := by
    calc
      _ = den x y (A.i+(i-A.i)) (A.j+(j-A.j)) (A.n*(n/A.n)) := by
        simp only [den,pow_add,Nat.cast_mul]
        ring
      _ = _ := by rw [Nat.add_sub_of_le hi,Nat.add_sub_of_le hj,Nat.mul_div_cancel' hn]
  rw [Nat.add_sub_of_le hi,mul_assoc,he] at hv
  exact hv

theorem Fits.add (h : Fits c x y A a) (k : Fits c x y B b) :
    Fits c x y (Form.add c A B) (a+b) := by
  refine ⟨Nat.lcm_pos h.1 k.1,?_⟩
  rw [add_mul]
  exact (h.align (le_max_left _ _) (le_max_left _ _) (Nat.dvd_lcm_left _ _)).add
    (k.align (le_max_right _ _) (le_max_right _ _) (Nat.dvd_lcm_right _ _))

def accepts (c : Config) (A : Form) : Bool :=
  Code.Accepts c (c.span*(A.j+1)) A.i A.data.neg A.data.pos

theorem Fits.nonneg (h : Fits c x y A a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hn : accepts c A = true) : 0 ≤ a := by
  have hp : 0 < den x y A.i A.j A.n := by
    have := h.1
    unfold den
    positivity
  exact nonneg_of_mul_nonneg_left (h.2.nonneg hx hy hn) hp

end Form

#print axioms Form.Fits.nonneg

end
end Landau.Sharp.Digits
