module
public import Sharp.Deficit29BarrierCore
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Lagoon
variable {d : ℕ}

variable {t k a : ℝ} {n : ℕ} {f B : ℝ → ℝ}

/-- Positive maxima of a signed deviation from the comparison
polynomial are excluded also at the right endpoint. -/
theorem upper (ht : 0 ≤ t) (hk : 0 ≤ k) (ha : 0 < a)
    (h0 : f 0 = 0) (hc : ContinuousOn f (Icc 0 t))
    (hd : ∀ s ∈ Ioc 0 t, DifferentiableAt ℝ f s)
    (hb : ∀ s ∈ Ioc 0 t, 0 ≤ B s)
    (he : ∀ s ∈ Ioc 0 t, B s*deriv f s + a*f s ≤ B s*(k*((n:ℝ)+1)*s^n)) :
    f t ≤ k*t^(n+1) := by
  let g (s : ℝ) := f s-k*s^(n+1)
  have hg : ContinuousOn g (Icc 0 t) :=
    hc.sub (continuousOn_const.mul (continuousOn_id.pow _))
  by_contra! hnot
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) hg
  have hpos : 0 < g s := (sub_pos.mpr hnot).trans_le (hm (right_mem_Icc.mpr ht))
  have hs0 : 0 < s := lt_of_le_of_ne hs.1 (by
    rintro rfl
    simp [g,h0] at hpos)
  have hst : s ∈ Ioc 0 t := ⟨hs0,hs.2⟩
  have hfs : 0 < f s := (show 0 ≤ k*s^(n+1) by positivity).trans_lt (sub_pos.mp hpos)
  have hp : HasDerivAt g (deriv f s-k*((n:ℝ)+1)*s^n) s := by
    convert (hd s hst).hasDerivAt.sub (((hasDerivAt_id' s).pow (n+1)).const_mul k) using 1
    norm_num [mul_assoc]
  have hm' := deficit29_max_deriv_nonneg hs0 hs.2 hm hp.differentiableAt
  rw [hp.deriv] at hm'
  exact (not_lt_of_ge (he s hst))
    (lt_add_of_le_of_pos (mul_le_mul_of_nonneg_left (sub_nonneg.mp hm') (hb s hst))
      (mul_pos ha hfs))

theorem envelope (ht : 0 ≤ t) (hk : 0 ≤ k) (ha : 0 < a)
    (h0 : f 0 = 0) (hc : ContinuousOn f (Icc 0 t))
    (hd : ∀ s ∈ Ioc 0 t, DifferentiableAt ℝ f s)
    (hb : ∀ s ∈ Ioc 0 t, 0 ≤ B s)
    (he : ∀ s ∈ Ioc 0 t, |B s*deriv f s + a*f s| ≤ B s*(k*((n:ℝ)+1)*s^n)) :
    |f t| ≤ k*t^(n+1) := by
  refine abs_le.mpr ⟨?_,upper ht hk ha h0 hc hd hb
    (fun s hs => (le_abs_self _).trans (he s hs))⟩
  rw [neg_le]
  refine upper (f:=fun s => -f s) ht hk ha (by simp [h0]) hc.neg
    (fun s hs => (hd s hs).neg) hb ?_
  intro s hs
  have hv : deriv (fun u => -f u) s = -deriv f s := (hd s hs).hasDerivAt.neg.deriv
  rw [hv]
  linarith only [(abs_le.mp (he s hs)).1]

#print axioms envelope

end Lagoon
end
end Landau.Sharp
