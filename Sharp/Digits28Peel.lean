module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
@[expose] public section
namespace Landau.Sharp.Digits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- A digit comparison for finite sums of monomials. -/
def check (b : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, p, q => p == 0 && q == 0
  | n+1, p, q => decide (p%b ≤ q%b) && check b n (p/b) (q/b)

def pack (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | i::L => b^i + pack b L

def readAt (f : ℕ → ℝ) : List ℕ → ℝ
  | [] => 0
  | i::L => f i + readAt f L

def zeros : List ℕ → ℕ
  | [] => 0
  | 0::L => zeros L + 1
  | (_+1)::L => zeros L

def peel : List ℕ → List ℕ
  | [] => []
  | 0::L => peel L
  | (i+1)::L => i :: peel L

theorem lengths (L : List ℕ) : zeros L + (peel L).length = L.length := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    cases i <;> simp only [zeros,peel,List.length_cons] <;> omega

theorem step_pack (b : ℕ) (L : List ℕ) :
    pack b L = zeros L + b*pack b (peel L) := by
  induction L with
  | nil => simp [pack,zeros,peel]
  | cons i L ih =>
    cases i <;> simp only [pack,zeros,peel,pow_zero,pow_succ,ih] <;> ring

theorem step_read (f : ℕ → ℝ) (L : List ℕ) :
    readAt f L = (zeros L:ℝ)*f 0 + readAt (fun n => f (n+1)) (peel L) := by
  induction L with
  | nil => simp [readAt,zeros,peel]
  | cons i L ih =>
    cases i <;> simp only [readAt,zeros,peel,ih,Nat.cast_add,Nat.cast_one] <;> ring

theorem split_pack {b : ℕ} {L : List ℕ} (h : L.length < b) :
    pack b L%b = zeros L ∧ pack b L/b = pack b (peel L) := by
  have hz : zeros L < b := by have := lengths L; omega
  rw [step_pack b L,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hz,
    Nat.add_mul_div_left _ _ (by omega : 0 < b),Nat.div_eq_of_lt hz,zero_add]
  exact ⟨rfl,rfl⟩

theorem nil_of_zero {b : ℕ} (hb : 0 < b) {L : List ℕ} (h : pack b L = 0) : L = [] := by
  cases L with
  | nil => rfl
  | cons i L =>
    have : 0 < b^i + pack b L := by positivity
    exact False.elim (this.ne' h)

theorem read_le {b n : ℕ} {L R : List ℕ} (hl : L.length < b) (hr : R.length < b)
    (hc : check b n (pack b L) (pack b R) = true)
    {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) : readAt f L ≤ readAt f R := by
  induction n generalizing L R f with
  | zero =>
    simp only [check,Bool.and_eq_true,beq_iff_eq] at hc
    rw [nil_of_zero (by omega : 0 < b) hc.1,nil_of_zero (by omega : 0 < b) hc.2]
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := split_pack hl
    obtain ⟨h₃,h₄⟩ := split_pack hr
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,h₁,h₂,h₃,h₄] at hc
    rw [step_read f L,step_read f R]
    refine add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hc.1) (hf 0))
      (ih ?_ ?_ hc.2 (fun i => hf (i+1)))
    · have := lengths L
      omega
    have := lengths R
    omega

#print axioms read_le

end
end Landau.Sharp.Digits
