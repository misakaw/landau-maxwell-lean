module
public import Sharp.Crate29Axis
@[expose] public section
namespace Landau.Sharp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Crate

open Splice (ID Edge Letter letter applyRow)
open Sill (Data)
open Digits
variable {x y r j S : ℝ} {d : Data}

/-- Polynomial approximation of a coefficient in the ODE after
removing the powers of time and inverse dimension. -/
def symbol : List Letter → Tube
  | [] => Tube.one
  | l::s => (tube l).mul (symbol s)

def unitJ : Tube := ⟨Poly.scale (Quota.frac 1 6) (1+Poly.X config),third,0⟩

def power : ℕ → Tube
  | 0 => Tube.one
  | n+1 => (power n).mul unitJ

def signed (s : ℤ) : Tube :=
  ⟨Poly.numZ s,Quota.unit s.natAbs,0⟩

def factor (s : ℤ) (e : ℕ) (w : List Letter) : Tube :=
  ((signed s).mul (power e)).mul (symbol w)

structure Chart (j x y r : ℝ) (d : Data) : Prop extends Envelope x y r d where
  center : x = 6*j-1
  pos : 0 < j
  small : j ≤ 1/3

theorem hit_sign (s : ℤ) (x y : ℝ) : Tube.Hit config x y (signed s) s := by
  refine ⟨_,Poly.holds_numZ _ _ _ _,?_,?_⟩
  · rw [signed, Quota.val_unit, ← Int.cast_abs, ← Int.natCast_natAbs]
    exact le_of_eq (Int.cast_natCast _ )
  simp only [signed,Quota.val_zero,zero_mul,sub_self,abs_zero,le_refl]

namespace Chart
variable (h : Chart j x y r d)
include h

theorem hit_j : Tube.Hit config x y unitJ j := by
  have hf := ((Poly.holds_one config x y).add (Poly.holds_X config x y)).scale (Quota.frac 1 6)
  rw [Quota.val_frac _ (by decide)] at hf
  rw [show ((1:ℕ):ℝ)/((6:ℕ):ℝ)*(1+x)=j by rw [h.center];norm_num;ring] at hf
  refine ⟨_,hf,?_,?_⟩
  · rw [abs_of_pos h.pos]
    simpa only [unitJ,third,Quota.val_frac _ (show 0 < 3 by decide),Nat.cast_one,
      Nat.cast_ofNat] using h.small
  simp only [unitJ,Quota.val_zero,zero_mul,sub_self,abs_zero,le_refl]

theorem hit_power (k : ℕ) : Tube.Hit config x y (power k) (j^k) := by
  induction k with
  | zero => rw [pow_zero]; exact Tube.hit_one _ _ _
  | succ k ih => rw [pow_succ]; exact ih.mul h.hit_j h.low h.high

theorem hit_word (w : List Letter) :
    Tube.Hit config x y (symbol w) (w.map (normalized d r)).prod := by
  induction w with
  | nil => exact Tube.hit_one _ _ _
  | cons l s ih =>
    exact (h.toEnvelope.hit l).mul ih h.low h.high

theorem hit_factor (s : ℤ) (e : ℕ) (w : List Letter) :
    Tube.Hit config x y (factor s e w) (s*j^e*(w.map (normalized d r)).prod) :=
  ((hit_sign _ _ _).mul (h.hit_power _) h.low h.high).mul (h.hit_word w) h.low h.high

#print axioms hit_factor
end Chart

end Crate
end
end Landau.Sharp
