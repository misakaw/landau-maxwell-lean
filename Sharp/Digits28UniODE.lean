module
public import Sharp.Digits28UniValue
public import Sharp.Digits28Calc
@[expose] public section
namespace Landau.Sharp.Digits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Uni

variable {ι : Type}

theorem eval_one (z : Series) : value 1 z = (start z : ℝ) := by
  induction z with
  | nil => simp [value,start]
  | cons p xs ih => obtain ⟨a,n⟩ := p; simp [value,start,ih]

theorem value_diff (q : ℝ) (z : Series) :
    ∃ D, HasDerivAt (fun x => value x z) D q ∧ -q*D = value q (speed z) := by
  induction z with
  | nil => exact ⟨0,hasDerivAt_const q (0:ℝ),by simp [speed,value]⟩
  | cons p xs ih =>
    obtain ⟨a,n⟩ := p
    obtain ⟨D,hD,he⟩ := ih
    have hn := ((hasDerivAt_id' q).pow n).const_mul (a:ℝ)
    refine ⟨_,hn.add hD,?_⟩
    rw [mul_add,he]
    cases n with
    | zero => simp [value,speed]
    | succ n =>
      simp [value,speed,pow_succ]
      ring

theorem weighted_div (z : Row ι) (q d : ℝ) (m : ι → ℝ) :
    weighted q (fun i => m i/d) z = weighted q m z/d := by
  induction z with
  | nil => simp [weighted]
  | cons p xs ih =>
    obtain ⟨a,n,i⟩ := p
    rw [weighted,weighted,ih,add_div,mul_div_assoc]

structure Table (ι : Type) where
  powers : ι → Series
  terms : ι → Row ι
  den : ℕ
  rate : ℕ

namespace Table

def sol (T : Table ι) (q : ℝ) (i : ι) := value q (T.powers i)/T.den
def slope (T : Table ι) (q : ℝ) (i : ι) := value q (speed (T.powers i))/T.den
def system (T : Table ι) (q : ℝ) (m : ι → ℝ) (i : ι) := weighted q m (T.terms i)/T.rate

def check (T : Table ι) (b : ℕ) (i : ι) :=
  NoCarry b (((Signed.num T.rate).mul (encode b (speed (T.powers i)))).add
    (compile b T.powers (T.terms i)).flip)

theorem certified (T : Table ι) {b : ℕ} (hb : 1 < b) (hr : 0 < T.rate)
    (i : ι) (hc : T.check b i = true) (q : ℝ) :
    T.slope q i = T.system q (T.sol q) i := by
  have he := noCarry hb
    (((Signed.fits_num (cfg b) 1 q 0 T.rate).mul
      (fits_value b q (speed (T.powers i)))).add
      (fits_weighted b q T.powers (T.terms i)).flip) hc
  have h := eq_neg_of_add_eq_zero_left he
  rw [neg_neg] at h
  unfold slope system sol
  rw [weighted_div,← h,mul_div_assoc,mul_div_cancel_left₀ _ (by positivity : (T.rate:ℝ) ≠ 0)]

theorem diff (T : Table ι) (q : ℝ) (i : ι) :
    ∃ D, HasDerivAt (fun x => T.sol x i) D q ∧ -q*D = T.slope q i := by
  obtain ⟨D,hD,he⟩ := value_diff q (T.powers i)
  exact ⟨_,hD.div_const _,by rw [slope,← mul_div_assoc,he]⟩

end Table

#print axioms Table.certified
#print axioms Table.diff

end Uni

end
end Landau.Sharp.Digits
