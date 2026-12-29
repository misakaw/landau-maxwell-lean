module
public import Sharp.Digits28Signed
@[expose] public section
namespace Landau.Sharp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Crate

open Digits
variable {c : Config} {a d u v w x y z : ℝ} {i j n b m : ℕ} {A B : Signed}

/-- The absolute value of the difference of two digits. -/
def gap (r s : ℕ) := (r-s)+(s-r)
def mass (b : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | n+1,p,q => gap (p%b) (q%b) + mass b n (p/b) (q/b)

/-- All digits below m must agree, all digits at and above n must
vanish. This is checked on both sides before using the norm bound. -/
def scan (b : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,p,q => (p == 0) && (q == 0)
  | n+1,m,p,q => (decide (m = 0) || (p%b == q%b)) &&
      scan b n (m-1) (p/b) (q/b)

theorem cast_gap (s t : ℕ) :
    (gap s t : ℝ) = |(s:ℝ)-t| := by
  unfold gap
  rcases le_total s t with hs|ht
  · rw [Nat.sub_eq_zero_of_le hs,zero_add,Nat.cast_sub hs,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hs)),neg_sub]
  rw [Nat.sub_eq_zero_of_le ht,add_zero,Nat.cast_sub ht,
    abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast ht))]

theorem scan_bound {L R : List ℕ} (hl : L.length < b) (hr : R.length < b)
    (hc : scan b n m (pack b L) (pack b R)) {f : ℕ → ℝ}
    (hf : ∀ i, m ≤ i → |f i| ≤ u) :
    |readAt f L-readAt f R| ≤ (mass b n (pack b L) (pack b R):ℝ)*u := by
  induction n generalizing m L R f with
  | zero =>
    simp only [scan,Bool.and_eq_true,beq_iff_eq] at hc
    rw [nil_of_zero (by omega : 0 < b) hc.1,nil_of_zero (by omega : 0 < b) hc.2]
    simp [mass]
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := split_pack hl
    obtain ⟨h₃,h₄⟩ := split_pack hr
    simp only [scan,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,
      h₁,h₂,h₃,h₄] at hc
    have ht := ih (m:=m-1) (L:=peel L) (R:=peel R) (f:=fun i => f (i+1))
      (by have := lengths L; omega) (by have := lengths R; omega)
      hc.2 (fun i hi => hf _ (by omega))
    rw [step_read f L,step_read f R,add_sub_add_comm,← sub_mul,mass,
      h₁,h₂,h₃,h₄,Nat.cast_add,cast_gap,add_mul]
    apply (abs_add_le _ _).trans
    refine add_le_add ?_ ht
    rw [abs_mul]
    rcases hc.1 with h|h
    · exact mul_le_mul_of_nonneg_left (hf 0 h.le) (abs_nonneg _)
    rw [h,sub_self,abs_zero,zero_mul,zero_mul]

#print axioms scan_bound

end Crate
end
end Landau.Sharp
