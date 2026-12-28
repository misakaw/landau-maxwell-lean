module
public import Sharp.Digits28UniODE
@[expose] public section
namespace Landau.Sharp.Digits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Uni

variable {ι : Type} {b : ℕ}

def agrees (b : ℕ) (w : ι → Series) (r : Row ι) (a : ℕ) (p : Series) (d : ℕ) :=
  NoCarry b (((Signed.num d).mul (compile b w r)).add ((Signed.num a).mul (encode b p)).flip)

theorem agrees_ok (hb : 1 < b) (w : ι → Series) (r : Row ι) (a : ℕ) (p : Series)
    (d : ℕ) (h : agrees b w r a p d = true) (q : ℝ) :
    d*weighted q (fun j => value q (w j)) r = a*value q p := by
  have he := noCarry hb
    (((Signed.fits_num (cfg b) 1 q 0 d).mul (fits_weighted b q w r)).add
      ((Signed.fits_num (cfg b) 1 q 0 a).mul (fits_value b q p)).flip) h
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg];exact he)

theorem extract (T : Table ι) (hT : 0 < T.den) {b : ℕ} (hb : 1 < b)
    {r : Row ι} {a : ℕ} (ha : 0 < a) {p : Series} {d : ℕ} (hd : 0 < d)
    (h : agrees b T.powers r (a*T.den) p d = true) (q : ℝ) :
    weighted q (T.sol q) r / a = value q p / d := by
  have he := agrees_ok hb _ _ _ _ _ h q
  rw [Nat.cast_mul] at he
  unfold Table.sol
  rw [weighted_div]
  field_simp
  linarith only [he]

def terms (x : Term) : Series → Term
  | [] => 0
  | (a,n)::xs => (Term.val a.toNat - Term.val (-a).toNat)*x^n+terms x xs

theorem terms_eval (x : Term) (p : Series) (q d : ℝ) :
    (terms x p).eval q d = value (x.eval q d) p := by
  induction p with
  | nil => simp [terms,value,Term.eval]
  | cons p xs ih =>
    obtain ⟨a,n⟩ := p
    have he : (a.toNat:ℝ) - ((-a).toNat:ℝ) = a := by
      have h : (a.toNat:ℤ) - ((-a).toNat:ℤ) = a := by omega
      exact_mod_cast h
    simp only [terms,value,Term.eval_add,Term.eval_mul,Term.eval_sub,Term.eval_pow,
      show ∀ n : ℕ, (Term.val n).eval q d = n from fun _ => rfl,he,ih]

#print axioms extract
#print axioms terms_eval

end Uni

end
end Landau.Sharp.Digits
