module

public import Landau.SampleWalk

@[expose] public section

/-! A conditional characteristic function. The test may depend on the
entire prefix of the walk, not just its present position. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


abbrev Load (d : ℕ) := Channel d → ℝ

def signature (δ : ℝ) (u : Load d) := uniform fun a => Real.cos (Real.sqrt δ * u a)

def phase (δ : ℝ) (u : Load d) (k l : ℕ) (w : Seed d) :=
  ∑ a, u a * (signal δ a l w - signal δ a k w)

theorem phase_past (δ : ℝ) (u : Load d) (hkl : k ≤ l) : Past l (phase δ u k l) := by
  intro w v he
  apply Finset.sum_congr rfl
  intro a _
  rw [signal_past _ _ _ _ _ he,((signal_past _ a k).mono hkl) _ _ he]

theorem phase_step (δ : ℝ) (u : Load d) (k l : ℕ) (w : Seed d) :
    phase δ u k (l+1) w =
      phase δ u k l w + if (w l).2 then Real.sqrt δ*u (w l).1 else -(Real.sqrt δ*u (w l).1) := by
  unfold phase
  have he (a : Channel d) : u a * (signal δ a (l+1) w - signal δ a k w) =
      u a * (signal δ a l w - signal δ a k w) + u a * kick δ a (w l) := by
    rw [signal_succ]; ring
  simp only [he,Finset.sum_add_distrib,kick,mul_ite,mul_zero,mul_neg]
  simp [mul_comm]

def Harmonic (F : ℝ → ℝ) := ∀ x y, (F (x+y)+F (x + -y))/2 = F x * Real.cos y

theorem harmonic_cos : Harmonic Real.cos := by
  intro x y
  rw [Real.cos_add,Real.cos_add,Real.cos_neg,Real.sin_neg]
  ring

theorem harmonic_sin : Harmonic Real.sin := by
  intro x y
  rw [Real.sin_add,Real.sin_add,Real.cos_neg,Real.sin_neg]
  ring

variable [NeZero d] {F : ℝ → ℝ} {g : Seed d → ℝ}

theorem Harmonic.next (hf : Harmonic F) (hg : Past k g) (δ : ℝ) (u : Load d)
    (hkl : k ≤ l) :
    (∫ w, g w * F (phase δ u k (l+1) w) ∂toss d) =
      (∫ w, g w * F (phase δ u k l w) ∂toss d) * signature δ u := by
  let J (v c : ℝ) (i : Event d) := v * F (c +
    if i.2 then Real.sqrt δ*u i.1 else -(Real.sqrt δ*u i.1))
  let H := fun w => J (g w) (phase δ u k l w)
  have hp : Past l H :=
    ((hg.mono hkl).pair (phase_past δ u hkl)).comp (fun p => J p.1 p.2)
  have he (v c : ℝ) : uniform (J v c) = v * F c * signature δ u := by
    rw [uniform_pair,signature,← uniform_mul]
    congr 1
    ext a
    change (v * F (c + Real.sqrt δ * u a) + v * F (c + -(Real.sqrt δ * u a)))/2 = _
    rw [← mul_add,mul_div_assoc,hf]
    ring
  simp_rw [phase_step]
  change (∫ w, H w (w l) ∂toss d) = _
  rw [hp.average]
  simp only [H,he,integral_mul_const]

theorem Harmonic.expect (hf : Harmonic F) (hg : Past k g) (δ : ℝ) (u : Load d)
    (hkl : k ≤ l) :
    (∫ w, g w * F (phase δ u k l w) ∂toss d) =
      (∫ w, g w ∂toss d) * F 0 * signature δ u ^ (l-k) := by
  induction l,hkl using Nat.le_induction with
  | base => simp [phase,integral_mul_const]
  | succ l hl ih =>
    rw [hf.next hg δ u hl,ih,show l+1-k=l-k+1 by omega,pow_succ,mul_assoc]

end
end Landau.Velocity.Walk
