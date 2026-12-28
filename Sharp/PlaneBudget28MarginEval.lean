module
public import Sharp.PlaneBudget28MarginCoeff

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
namespace PlaneAxis

def bernEvalAux : List ℝ → ℕ → ℕ → ℝ → ℝ
  | [], _, _, _ => 0
  | c::cs, n, i, z =>
      c*(Nat.choose n i : ℝ)*z^i*(1-z)^(n-i) + bernEvalAux cs n (i+1) z

def bernEvalRec (cs : List ℝ) (z : ℝ) : ℝ := bernEvalAux cs (cs.length-1) 0 z

def marginBernRec (u v : ℝ) : ℝ :=
  bernEvalRec marginCoeff0 u * (Nat.choose 5 0 : ℝ) * v^0 * (1-v)^5 +
  bernEvalRec marginCoeff1 u * (Nat.choose 5 1 : ℝ) * v^1 * (1-v)^4 +
  bernEvalRec marginCoeff2 u * (Nat.choose 5 2 : ℝ) * v^2 * (1-v)^3 +
  bernEvalRec marginCoeff3 u * (Nat.choose 5 3 : ℝ) * v^3 * (1-v)^2 +
  bernEvalRec marginCoeff4 u * (Nat.choose 5 4 : ℝ) * v^4 * (1-v)^1 +
  bernEvalRec marginCoeff5 u * (Nat.choose 5 5 : ℝ) * v^5 * (1-v)^0

theorem bernEvalAux_nonneg (cs : List ℝ) (n i : ℕ) (z : ℝ)
    (hc : ∀ c ∈ cs, 0 ≤ c) (hidx : i + cs.length ≤ n+1)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) : 0 ≤ bernEvalAux cs n i z := by
  induction cs generalizing i with
  | nil => simp [bernEvalAux]
  | cons c cs ih =>
    have hhead : 0 ≤ c := hc c (by simp)
    have htail : ∀ a ∈ cs, 0 ≤ a := by
      intro a ha
      exact hc a (by simp [ha])
    have hidx' : i + (cs.length+1) ≤ n+1 := by simpa using hidx
    have hi : i ≤ n := by omega
    have hnext : i+1+cs.length ≤ n+1 := by
      omega
    simp only [bernEvalAux]
    have hchoose : 0 ≤ (Nat.choose n i : ℝ) := Nat.cast_nonneg _
    have hzpow : 0 ≤ z^i := pow_nonneg hz _
    have htailarg : 0 ≤ 1-z := by linarith
    have htailpow : 0 ≤ (1-z)^(n-i) := pow_nonneg htailarg _
    exact add_nonneg (by positivity) (ih (i+1) htail hnext)

theorem bernEvalRec_nonneg (cs : List ℝ) {z : ℝ}
    (hc : ∀ c ∈ cs, 0 ≤ c) (hz : 0 ≤ z) (hz1 : z ≤ 1) : 0 ≤ bernEvalRec cs z := by
  unfold bernEvalRec
  apply bernEvalAux_nonneg cs (cs.length-1) 0 z hc
  · omega
  · exact hz
  · exact hz1

end PlaneAxis
end
end Landau.Sharp
