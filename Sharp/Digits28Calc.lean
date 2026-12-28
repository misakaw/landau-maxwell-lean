module
public import Sharp.Digits28Chart
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Topology.Order.DenselyOrdered
@[expose] public section
namespace Landau.Sharp.Digits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Term

def dx : Term → Term
  | .X => 1
  | .Y => 0
  | .val _ => 0
  | .neg f => -f.dx
  | .add f g => f.dx+g.dx
  | .mul f g => f.dx*g+f*g.dx
  | .pow f m => (Term.val m)*f^(m-1)*f.dx
  | .frac f m => f.dx / m

theorem derivative (f : Term) (x y : ℝ) :
    HasDerivAt (fun z => f.eval z y) (f.dx.eval x y) x := by
  induction f with
  | X => simpa [eval,dx] using hasDerivAt_id' x
  | Y => simpa [eval,dx] using hasDerivAt_const x y
  | val n => simpa [eval,dx] using hasDerivAt_const x (n:ℝ)
  | neg f h => exact h.neg
  | add f g h k => exact h.add k
  | mul f g h k => exact h.mul k
  | pow f n h => exact h.pow n
  | frac f m h => exact h.div_const _

theorem cont₂ (f : Term) (x : ℝ) : Continuous (fun y => f.eval x y) := by
  induction f with
  | X => exact continuous_const
  | Y => exact continuous_id
  | val n => exact continuous_const
  | neg f h => exact h.neg
  | add f g h k => exact h.add k
  | mul f g h k => exact h.mul k
  | pow f n h => exact h.pow _
  | frac f m h => exact h.div_const _

theorem cont₁ (f : Term) (y : ℝ) : Continuous (fun x => f.eval x y) :=
  continuous_iff_continuousAt.mpr fun x => (f.derivative x y).continuousAt

end Term

open Set

theorem close_bound {l u : ℝ} {f : ℝ → ℝ} (hc : Continuous f)
    (hl : l < u) (h : ∀ x ∈ Ico l u, 0 ≤ f x) {x : ℝ} (hx : x ∈ Icc l u) :
    0 ≤ f x := by
  have hs : Ico l u ⊆ {x | 0 ≤ f x} := fun t ht => h t ht
  have he := closure_minimal hs (isClosed_le continuous_const hc)
  rw [closure_Ico hl.ne] at he
  exact he hx

theorem nonneg {c : Config} {s t : Segment} {f : Term}
    (hs : 0 < s.d) (ht : 0 < t.d) (hv : verify c s t f = true)
    (hx : s.lo < s.hi) (hy : t.lo < t.hi)
    {x y : ℝ} (ha : x ∈ Icc s.lo s.hi) (hb : y ∈ Icc t.lo t.hi) :
    0 ≤ f.eval x y := by
  refine close_bound (f.cont₁ y) hx (fun u hu => ?_) ha
  exact close_bound (f.cont₂ u) hy
    (fun _ hw => nonneg_open hs ht hv hu.1 hu.2 hw.1 hw.2) hb

#print axioms Term.derivative
#print axioms nonneg

end
end Landau.Sharp.Digits
