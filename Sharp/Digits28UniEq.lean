module
public import Sharp.Digits28Signed
@[expose] public section
namespace Landau.Sharp.Digits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Uni

/-- Equality of the integer encodings implies equality after any
real specialization, provided that the digits cannot carry. -/
theorem read_eq {b : ℕ} (hb : 1 < b) {L R : List ℕ} (hl : L.length < b)
    (hr : R.length < b) (h : pack b L = pack b R) (f : ℕ → ℝ) :
    readAt f L = readAt f R := by
  generalize hn : pack b L = n at *
  induction n using Nat.strong_induction_on generalizing L R f with
  | ind n ih =>
    by_cases hp : n = 0
    · rw [nil_of_zero (by omega : 0 < b) (hn.trans hp),
        nil_of_zero (by omega : 0 < b) (h.symm.trans hp)]
    obtain ⟨h₁,h₂⟩ := split_pack hl
    obtain ⟨h₃,h₄⟩ := split_pack hr
    rw [hn] at h₁ h₂
    rw [← h] at h₃ h₄
    rw [step_read f L,step_read f R,← h₁,← h₃]
    apply congrArg (fun t => (↑(n % b) : ℝ)*f 0+t)
    refine (ih (n/b) (Nat.div_lt_self (by omega) hb)
      (show (peel L).length < b by have := lengths L;omega)
      (show (peel R).length < b by have := lengths R;omega)
      (fun i => f (i+1)) ?_ ?_) <;> first | exact h₄ | exact h₂.symm

def cfg (b : ℕ) : Config := ⟨b,1⟩
def NoCarry (b : ℕ) (z : Signed) : Bool :=
  decide (z.pos.n < b) && decide (z.neg.n < b) && z.pos.value == z.neg.value

theorem noCarry {b : ℕ} (hb : 1 < b) {q v : ℝ} {z : Signed}
    (hv : Signed.Fits (cfg b) 1 q 0 z v) (he : NoCarry b z = true) : v = 0 := by
  obtain ⟨s,t,⟨L,hL,h₁,h₂,h₃⟩,⟨R,hR,h₄,h₅,h₆⟩,rfl⟩ := hv
  simp only [NoCarry,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,h₁,h₂,h₄,h₅,cfg] at he
  have hl : (L.map (key 1)).length < b := by simpa using he.1.1
  have hr : (R.map (key 1)).length < b := by simpa using he.1.2
  have hh := read_eq hb hl hr (by rw [pack_key,pack_key];exact he.2) (atKey 1 q 1)
  rw [read_key 1 q (by decide : 0 < 1) hL,read_key 1 q (by decide : 0 < 1) hR] at hh
  exact sub_eq_zero.mpr (h₃.trans (hh.trans h₆.symm))

def unit (b i : ℕ) : Signed := ⟨⟨1,b^i⟩,Code.num 0⟩

theorem fits_unit (b i : ℕ) (q : ℝ) : Signed.Fits (cfg b) 1 q 0 (unit b i) (q^i) := by
  refine ⟨q^i,_,⟨[(0,i)],?_,rfl,?_,?_⟩,Code.fits_num (cfg b) 1 q 0 0,by simp⟩
  · simp [Width]
  · simp [unit,series,cfg]
  · simp [series]

#print axioms noCarry

end Uni

end
end Landau.Sharp.Digits
