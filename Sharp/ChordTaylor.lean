module
public import Sharp.ChordBranch
public import Sharp.ClockTaylor
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Chord

def Remainder (f : Space d → ℝ) (p : Space d → Space d) (K : ℝ) : Prop :=
  ∀ x y, |f (x+y) - f x - pairV (p x) y| ≤ K*r2 y

variable {f : Space d → ℝ} {p : Space d → Space d} {K : ℝ}

theorem compact_remainder (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ K : ℝ, 0 ≤ K ∧ Remainder f (fun x i => D i f x) K := by
  obtain ⟨C,hC⟩ := clock_taylor hf hc
  refine ⟨|C|,abs_nonneg _,fun x y => ?_⟩
  have hy := hC x y 1 zero_lt_one
  simp only [one_smul,one_mul,one_pow] at hy
  exact hy.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (r2_nonneg _))

theorem Remainder.move (hr : Remainder f p K) (hK : 0 ≤ K)
    (hd : 2 ≤ d) (hh : 0 ≤ h) (hle : h ≤ 1) (M : Space d) (a : Event d) :
    Remainder (conditionalStep M h a f) (condGrad M h a p) (K*gain d h) := by
  intro x y
  have hp := hr (turn h a x + shift M h a) (turn h a y)
  have hm := hr (turn h a x - shift M h a) (turn h a y)
  have hb := mul_le_mul_of_nonneg_left (turn_upper hd hh hle a y) hK
  rw [condGrad,← duality,projection_pair]
  simp only [conditionalStep,kick,binary,turn_add]
  rw [add_right_comm (turn h a x) (turn h a y) (shift M h a),
    add_sub_right_comm (turn h a x) (turn h a y) (shift M h a)]
  rw [abs_le] at hp hm ⊢
  constructor <;> linarith only [hp.1,hp.2,hm.1,hm.2,hb]

theorem Remainder.sign (hr : Remainder f p K) (x v : Space d) :
    |(f (x+v)-f (x-v))/2 -
      (pairV (p (x+v)) v + pairV (p (x-v)) v)/2| ≤ 2*K*r2 v := by
  have hp := hr (x-v) ((2:ℝ) • v)
  have hm := hr (x+v) ((-2:ℝ) • v)
  rw [show x-v+(2:ℝ) • v = x+v by module,pair_smul,r2_smul,abs_le] at hp
  rw [show x+v+(-2:ℝ) • v = x-v by module,pair_smul,r2_smul,abs_le] at hm
  exact abs_le.mpr ⟨by linarith only [hp.1,hm.2], by linarith only [hp.2,hm.1]⟩

#print axioms Remainder.move
#print axioms Remainder.sign

end Chord

end
end Landau.Sharp
