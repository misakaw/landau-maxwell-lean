module
public import Sharp.Pack29Ratio
@[expose] public section
namespace Landau.Sharp.Digits.Vector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace Ratio

def join (p q : Exponent) : Exponent :=
  (max p.1 q.1,max p.2.1 q.2.1,max p.2.2.1 q.2.2.1,max p.2.2.2 q.2.2.2)

def gap (p q : Exponent) : Exponent :=
  (p.1-q.1,p.2.1-q.2.1,p.2.2.1-q.2.2.1,p.2.2.2-q.2.2.2)

theorem restore {p q : Exponent} (h : p ≤ q) : p+gap q p = q := by
  rcases p with ⟨i,j,k,l⟩
  rcases q with ⟨a,b,c,d⟩
  simp only [gap,Prod.mk_add_mk,Nat.add_sub_of_le h.1,Nat.add_sub_of_le h.2.1,
    Nat.add_sub_of_le h.2.2.1,Nat.add_sub_of_le h.2.2.2]

def align (A : Ratio) (c : Radix) (p : Exponent) (n : ℕ) :=
  A.v.mul (factor c (gap p A.p) (n/A.n))

def add (c : Radix) (A B : Ratio) : Ratio :=
  let p := join A.p B.p
  let n := Nat.lcm A.n B.n
  ⟨(A.align c p n).add (B.align c p n),p,n⟩

variable {c : Radix} {u : Point} {A B : Ratio} {a b : ℝ} {p : Exponent} {n : ℕ}

theorem Fits.align (h : Fits c u A a) (hp : A.p ≤ p) (hn : A.n ∣ n) :
    Value.Fits c u p (A.align c p n) (a*den u p n) := by
  have hv := h.2.mul (fits_factor c u (gap p A.p) (n/A.n))
  rw [restore hp,mul_assoc,den_mul,restore hp,Nat.mul_div_cancel' hn] at hv
  exact hv

theorem Fits.add (h : Fits c u A a) (k : Fits c u B b) :
    Fits c u (Ratio.add c A B) (a+b) := by
  refine ⟨Nat.lcm_pos h.1 k.1,?_⟩
  have hl : A.p ≤ join A.p B.p :=
    ⟨le_max_left _ _,le_max_left _ _,le_max_left _ _,le_max_left _ _⟩
  have hr : B.p ≤ join A.p B.p :=
    ⟨le_max_right _ _,le_max_right _ _,le_max_right _ _,le_max_right _ _⟩
  rw [add_mul]
  exact (h.align hl (Nat.dvd_lcm_left _ _)).add (k.align hr (Nat.dvd_lcm_right _ _))

def accepts (c : Radix) (A : Ratio) := Value.valid c
  (c.p*(c.q*(c.r*(A.p.2.2.2+1)))) A.p A.v

theorem Fits.nonneg (h : Fits c u A a) (hu : u.positive)
    (hv : accepts c A = true) : 0 ≤ a := by
  have hp := h.1
  have ht : 0 < den u A.p A.n := by
    obtain ⟨hx,hy,hz,hw⟩ := hu
    unfold den
    positivity
  exact nonneg_of_mul_nonneg_left (h.2.nonneg hu hv) ht

#print axioms Fits.nonneg
end Ratio

end
end Landau.Sharp.Digits.Vector
