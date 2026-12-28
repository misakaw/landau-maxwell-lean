module
public import Sharp.SpeedShape
public import Sharp.ChordModes
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Speed

variable {g q L x R M p a : ℝ}

def scalarJ (q g t x : ℝ) :=
  1/(2*t)+(2*g+1/q)*(x-1)+2*t*g^2*(x-1)^2

theorem square_expand (q g x p w : ℝ) (ht : 0 < t) :
    2*(((1/(2*Real.sqrt t)+g*(x-1)*Real.sqrt t)*w +
      Real.sqrt t*p)^2 + (x-1)*w^2/(2*q)) =
    scalarJ q g t x*w^2 + (1+2*g*t*(x-1))*(2*w*p) + 2*t*p^2 := by
  have hs := Real.sq_sqrt ht.le
  have hp := Real.sqrt_pos.mpr ht
  unfold scalarJ
  generalize Real.sqrt t = z at hs hp ⊢
  rw [← hs]
  field_simp
  ring

theorem root_cancel (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (hx : 0 ≤ x) (i : Fin d) :
    2*Real.sqrt (prescribed μ (t*x) i)*clockRootD μ i t x =
      -relaxationRate d*x*thermalFactor d (t*x)*Chord.offset μ i := by
  rcases hx.eq_or_lt with he|he
  · simp [← he,clockRootD]
  rw [clockRootD,clockRoot,mul_div_cancel₀ _ (by
    have := prescribed_strict hd hs (mul_pos ht he) i
    positivity)]
  unfold driftRate relaxationRate prescribed Chord.offset
  ring

theorem decompose (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (hx : 0 ≤ x) (i : Fin d) (g : ℝ) :
    2*Real.exp (2*g*t*(x-1))*
      (((1/(2*Real.sqrt t)+g*(x-1)*Real.sqrt t)*Real.sqrt (prescribed μ (t*x) i)+
        Real.sqrt t*clockRootD μ i t x)^2 +
        (x-1)*prescribed μ (t*x) i/(2*order d)) =
      Real.exp (2*g*t*(x-1))*scalarJ (order d) g t x +
      Chord.offset μ i * skew (order d) g (relaxationRate d) t x +
      Real.exp (2*g*t*(x-1))*(2*t*(clockRootD μ i t x)^2) := by
  have hm := (hs.prescribed_allowed hd (mul_nonneg ht.le hx)).nonneg i
  have h := square_expand (order d) g x (clockRootD μ i t x)
    (Real.sqrt (prescribed μ (t*x) i)) ht
  rw [Real.sq_sqrt hm,root_cancel hd hs ht hx i] at h
  have hk : Real.exp (-(2*g*(1-x)+relaxationRate d*x)*t) =
      Real.exp (2*g*t*(x-1))*thermalFactor d (t*x) := by
    rw [thermalFactor,← Real.exp_add]
    congr 1
    ring
  rw [mul_comm (2:ℝ) (Real.exp _),mul_assoc,h,skew,hk]
  have hM : prescribed μ (t*x) i = 1+thermalFactor d (t*x)*Chord.offset μ i := rfl
  rw [hM]
  unfold scalarJ
  ring

#print axioms decompose

end Speed

end
end Landau.Sharp
