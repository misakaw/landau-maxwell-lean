module
public import Sharp.Pack29Key
@[expose] public section
namespace Landau.Sharp.Digits.Vector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

/-- A signed integer encoding of the polynomial, together with a bound
on the sum of the absolute values of its coefficients. -/
structure Value where
  size : ℕ
  data : ℤ

structure Point where
  x : ℝ
  y : ℝ
  z : ℝ
  w : ℝ

def Point.positive (u : Point) := 0 ≤ u.x ∧ 0 ≤ u.y ∧ 0 ≤ u.z ∧ 0 ≤ u.w

namespace Value

def num (n : ℕ) : Value := ⟨n,n⟩
def basis (c : Radix) (a : Exponent) : Value := ⟨1,↑(base c.bits^(key c a))⟩
def add (a b : Value) : Value := ⟨a.size+b.size,a.data+b.data⟩
def mul (a b : Value) : Value := ⟨a.size*b.size,a.data*b.data⟩
def flip (a : Value) : Value := ⟨a.size,-a.data⟩
def power (a : Value) : ℕ → Value
  | 0 => num 1
  | m+1 => (a.power m).mul a

def Fits (c : Radix) (u : Point) (p : Exponent) (A : Value) (a : ℝ) : Prop :=
  ∃ L R : List Exponent, Width L p ∧ Width R p ∧
    A.size = L.length+R.length ∧
    A.data = (encoded c L:ℤ)-encoded c R ∧
    a = series u.x u.y u.z u.w L - series u.x u.y u.z u.w R

variable {c : Radix} {u : Point} {p q : Exponent} {A B : Value} {a b : ℝ}

theorem fits_num (c : Radix) (u : Point) (p : Exponent) (m : ℕ) :
    Fits c u p (num m) m := by
  refine ⟨List.replicate m (0,0,0,0),[],?_,by simp [Width],by simp [num],?_,?_⟩
  · intro q hq
    rw [(List.mem_replicate.mp hq).2]
    exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  · simp [num,encoded,series_const,series]
  simp [series_const,series]

theorem fits_basis (c : Radix) (u : Point) (p : Exponent) :
    Fits c u p (basis c p) (u.x^p.1*u.y^p.2.1*u.z^p.2.2.1*u.w^p.2.2.2) := by
  refine ⟨[p],[],by simp [Width],by simp [Width],rfl,?_,by simp [series]⟩
  simp [basis,← packed,pack]

theorem Fits.grow (h : Fits c u p A a) (hp : p ≤ q) : Fits c u q A a := by
  obtain ⟨L,R,hl,hr,h⟩ := h
  exact ⟨L,R,hl.grow hp,hr.grow hp,h⟩

theorem Fits.flip (h : Fits c u p A a) : Fits c u p A.flip (-a) := by
  obtain ⟨L,R,hl,hr,h₁,h₂,h₃⟩ := h
  exact ⟨R,L,hr,hl,by rw [Value.flip,h₁,add_comm],by simp [Value.flip,h₂],by rw [h₃,neg_sub]⟩

theorem Fits.add (h : Fits c u p A a) (g : Fits c u p B b) :
    Fits c u p (A.add B) (a+b) := by
  obtain ⟨L,R,hl,hr,h₁,h₂,h₃⟩ := h
  obtain ⟨M,N,hm,hn,g₁,g₂,g₃⟩ := g
  refine ⟨L++M,R++N,hl.append hm,hr.append hn,?_,?_,?_⟩
  · simp only [Value.add,h₁,g₁,List.length_append];omega
  · simp only [Value.add,h₂,g₂,encoded,series_append,Nat.cast_add];ring
  rw [h₃,g₃,series_append,series_append];ring

theorem Fits.mul (h : Fits c u p A a) (g : Fits c u q B b) :
    Fits c u (p+q) (A.mul B) (a*b) := by
  obtain ⟨L,R,hl,hr,h₁,h₂,h₃⟩ := h
  obtain ⟨M,N,hm,hn,g₁,g₂,g₃⟩ := g
  refine ⟨times L M++times R N,times L N++times R M,(hl.times hm).append (hr.times hn),
    (hl.times hn).append (hr.times hm),?_,?_,?_⟩
  · simp only [Value.mul,h₁,g₁,List.length_append,times_len];ring
  · simp only [Value.mul,h₂,g₂,encoded,series_append,series_times,Nat.cast_add,Nat.cast_mul]
    ring
  simp only [h₃,g₃,series_append,series_times]
  ring

#print axioms Fits.mul
end Value

end
end Landau.Sharp.Digits.Vector
