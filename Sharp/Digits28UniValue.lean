module
public import Sharp.Digits28UniEq
@[expose] public section
namespace Landau.Sharp.Digits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Uni

abbrev Series := List (ℤ × ℕ)
abbrev Row (ι : Type) := List (ℤ × ℕ × ι)

def scalar (_b : ℕ) (a : ℤ) : Signed :=
  (Signed.num a.toNat).add (Signed.num (-a).toNat).flip

def encode (b : ℕ) : Series → Signed
  | [] => Signed.num 0
  | (a,n)::xs => ((scalar b a).mul (unit b n)).add (encode b xs)

def value (q : ℝ) : Series → ℝ
  | [] => 0
  | (a,n)::xs => a*q^n+value q xs

def start : Series → ℤ
  | [] => 0
  | (a,_)::xs => a+start xs

def speed : Series → Series
  | [] => []
  | (a,n)::xs => (-a*n,n)::speed xs

variable {ι : Type}

def weighted (q : ℝ) (m : ι → ℝ) : Row ι → ℝ
  | [] => 0
  | (a,n,i)::xs => a*q^n*m i+weighted q m xs

def compile (b : ℕ) (w : ι → Series) : Row ι → Signed
  | [] => Signed.num 0
  | (a,n,i)::xs =>
    (((scalar b a).mul (unit b n)).mul (encode b (w i))).add (compile b w xs)

theorem fits_scalar (b : ℕ) (q : ℝ) (a : ℤ) :
    Signed.Fits (cfg b) 1 q 0 (scalar b a) a := by
  have hh := (Signed.fits_num (cfg b) 1 q 0 a.toNat).add
    (Signed.fits_num (cfg b) 1 q 0 (-a).toNat).flip
  have he : (a.toNat:ℝ) + -((-a).toNat:ℝ) = a := by
    have he' : (a.toNat:ℤ) + -((-a).toNat:ℤ) = a := by omega
    exact_mod_cast he'
  rw [he] at hh
  exact hh

theorem fits_value (b : ℕ) (q : ℝ) (z : Series) :
    Signed.Fits (cfg b) 1 q 0 (encode b z) (value q z) := by
  induction z with
  | nil => simpa only [Nat.cast_zero,encode,value] using Signed.fits_num (cfg b) 1 q 0 0
  | cons p xs ih =>
    obtain ⟨a,n⟩ := p
    exact ((fits_scalar b q a).mul (fits_unit b n q)).add ih

theorem fits_weighted (b : ℕ) (q : ℝ) (w : ι → Series) (z : Row ι) :
    Signed.Fits (cfg b) 1 q 0 (compile b w z) (weighted q (fun i => value q (w i)) z) := by
  induction z with
  | nil => simpa only [Nat.cast_zero,compile,weighted] using Signed.fits_num (cfg b) 1 q 0 0
  | cons p xs ih =>
    obtain ⟨a,n,i⟩ := p
    exact (((fits_scalar b q a).mul (fits_unit b n q)).mul (fits_value b q _)).add ih

#print axioms fits_weighted

end Uni

end
end Landau.Sharp.Digits
