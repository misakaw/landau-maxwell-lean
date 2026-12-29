module
public import Sharp.Pack29Chart
@[expose] public section
namespace Landau.Sharp.Digits.Vector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Set

theorem Expr.cont (f : Expr) {x y z w : ℝ → ℝ}
    (hx : Continuous x) (hy : Continuous y) (hz : Continuous z) (hw : Continuous w) :
    Continuous (fun t => f.eval (x t) (y t) (z t) (w t)) := by
  induction f with
  | X => exact hx
  | Y => exact hy
  | Z => exact hz
  | W => exact hw
  | val n => exact continuous_const
  | neg f h => exact h.neg
  | add f g h k => exact h.add k
  | mul f g h k => exact h.mul k
  | pow f n h => exact h.pow _
  | frac f m h => exact h.div_const _

def Proper (s : Segment) : Prop := 0 < s.d ∧ s.lo < s.hi

/-- If the packed-integer certificate checks, the polynomial is
nonnegative throughout the closed product, including all faces. -/
theorem nonneg {c : Radix} {s t r l : Segment} {f : Expr}
    (hs : Proper s) (ht : Proper t) (hr : Proper r) (hl : Proper l)
    (hv : verify c s t r l f = true) {x y z w : ℝ}
    (hx : x ∈ Icc s.lo s.hi) (hy : y ∈ Icc t.lo t.hi)
    (hz : z ∈ Icc r.lo r.hi) (hw : w ∈ Icc l.lo l.hi) :
    0 ≤ f.eval x y z w := by
  refine close_bound (f.cont continuous_id continuous_const continuous_const continuous_const)
    hs.2 (fun a ha => ?_) hx
  refine close_bound (f.cont continuous_const continuous_id continuous_const continuous_const)
    ht.2 (fun b hb => ?_) hy
  refine close_bound (f.cont continuous_const continuous_const continuous_id continuous_const)
    hr.2 (fun d hd => ?_) hz
  refine close_bound (f.cont continuous_const continuous_const continuous_const continuous_id)
    hl.2 (fun _ he => ?_) hw
  exact nonneg_open hs.1 ht.1 hr.1 hl.1 hv ha hb hd he

#print axioms nonneg

end
end Landau.Sharp.Digits.Vector
