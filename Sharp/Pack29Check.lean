module
public import Sharp.Pack29Value
@[expose] public section
namespace Landau.Sharp.Digits.Vector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace Value

variable {c : Radix} {u : Point} {p : Exponent} {A : Value} {a : ℝ}

def timesN (p : Exponent) (m : ℕ) : Exponent :=
  (p.1*m,p.2.1*m,p.2.2.1*m,p.2.2.2*m)

theorem Fits.power (h : Fits c u p A a) (m : ℕ) :
    Fits c u (timesN p m) (A.power m) (a^m) := by
  induction m with
  | zero => simpa only [Value.power,pow_zero,Nat.cast_one] using fits_num c u (timesN p 0) 1
  | succ m ih =>
    have he : timesN p (m+1) = timesN p m+p := by
      simp only [timesN,Nat.mul_succ]
      rfl
    rw [he,pow_succ,Value.power]
    exact ih.mul h

def valid (c : Radix) (m : ℕ) (p : Exponent) (A : Value) : Bool :=
  let g := mask c.bits m
  let b := A.data+(g:ℤ)
  let z := b.toNat
  decide (p.1 < c.p) && decide (p.2.1 < c.q) && decide (p.2.2.1 < c.r) &&
    decide (A.size < 2^c.bits) && decide (0 ≤ b) && decide (z < base c.bits^m) &&
    (z &&& g == g)

theorem Fits.nonneg (h : Fits c u p A a) (hu : u.positive) {m : ℕ}
    (hv : valid c m p A = true) : 0 ≤ a := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,hs⟩,h₀⟩,hz⟩,hg⟩ := hv
  have hp : Within c p := ⟨h₁,h₂,h₃⟩
  obtain ⟨L,R,hl,hr,hsize,hdata,ha⟩ := h
  rw [ha,← decoded c _ _ _ _ hp hl,← decoded c _ _ _ _ hp hr]
  apply sub_nonneg.mpr
  refine read_guard (k:=c.bits) ?_ ?_ ?_ hz hg ?_
  · rw [List.length_map];omega
  · rw [List.length_map];omega
  · rw [packed,packed]
    have hb := Int.toNat_of_nonneg h₀
    omega
  intro i
  obtain ⟨hx,hy,hz',hw⟩ := hu
  unfold atKey
  positivity

#print axioms Fits.nonneg
end Value

end
end Landau.Sharp.Digits.Vector
