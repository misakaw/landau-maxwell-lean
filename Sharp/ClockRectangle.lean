module
public import Landau.WalkContinuous
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


/-- Mixed quotient of the covariance, based at a single positive time. -/
def clockRect (f : ℝ → ℝ → ℝ) (t h k : ℝ) :=
  (f (t+h) (t+k) - f (t+h) t - (f t (t+k) - f t t)) / (h*k)

theorem clock_mvt {f p : ℝ → ℝ} {t h : ℝ}
    (hf : ∀ x, 0 < x → HasDerivAt f (p x) x)
    (ht : 0 < t) (hh : h ≠ 0) (ht' : 0 < t+h) :
    ∃ x, 0 < x ∧ |x-t| ≤ |h| ∧ (f (t+h)-f t)/h = p x := by
  rcases lt_or_gt_of_ne hh with hneg|hpos
  · have hs : t+h < t := by linarith
    obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f p hs
      (fun z hz => (hf z (ht'.trans_le hz.1)).continuousAt.continuousWithinAt)
      (fun z hz => hf z (ht'.trans hz.1))
    refine ⟨x,ht'.trans hx.1,?_,?_⟩
    · rw [abs_of_neg (sub_neg.mpr hx.2),abs_of_neg hneg]
      linarith [hx.1]
    · rw [he,show t-(t+h) = -h by ring,div_neg,← neg_div,neg_sub]
  · have hs : t < t+h := by linarith
    obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f p hs
      (fun z hz => (hf z (ht.trans_le hz.1)).continuousAt.continuousWithinAt)
      (fun z hz => hf z (ht.trans hz.1))
    refine ⟨x,ht.trans hx.1,?_,?_⟩
    · rw [abs_of_pos (sub_pos.mpr hx.1),abs_of_pos hpos]
      linarith [hx.2]
    · rw [he,add_sub_cancel_left]

theorem clock_rect_point {f p q : ℝ → ℝ → ℝ} {t h k : ℝ}
    (hf : ∀ a b, 0 < a → 0 < b → HasDerivAt (fun u => f u b) (p a b) a)
    (hp : ∀ a b, 0 < a → 0 < b → HasDerivAt (p a) (q a b) b)
    (ht : 0 < t) (hh : h ≠ 0) (hk : k ≠ 0) (ht' : 0 < t+h) (ht'' : 0 < t+k) :
    ∃ a b, 0 < a ∧ 0 < b ∧ |a-t| ≤ |h| ∧ |b-t| ≤ |k| ∧ clockRect f t h k = q a b := by
  obtain ⟨a,ha,ha',he⟩ := clock_mvt
    (f := fun x => f x (t+k) - f x t) (p := fun x => p x (t+k) - p x t)
    (fun x hx => (hf x _ hx ht'').sub (hf x _ hx ht)) ht hh ht'
  obtain ⟨b,hb,hb',he'⟩ := clock_mvt (f := p a) (p := q a)
    (fun y hy => hp a y ha hy) ht hk ht''
  refine ⟨a,b,ha,hb,ha',hb',?_⟩
  rw [clockRect,← div_div,he,he']

def clockBox := Ioi (0:ℝ) ×ˢ (Ioi (0:ℝ) ×ˢ Icc (0:ℝ) 1)

def clockCont (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun x : ℝ × ℝ × ℝ => f x.1 x.2.1 x.2.2) clockBox

theorem clockCont.line {f : ℝ → ℝ → ℝ → ℝ} (hf : clockCont f)
    (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (f a b) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one]
  exact ContinuousOn.comp (g := fun x : ℝ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (f := fun x => (a,b,x)) hf (by fun_prop) (fun _ hx => ⟨ha,hb,hx⟩)

theorem clockCont.near {q : ℝ → ℝ → ℝ → ℝ} (hq : clockCont q)
    (ht : 0 < t) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ a b x, |a-t| < δ → |b-t| < δ → x ∈ Icc (0:ℝ) 1 →
      |q a b x - q t t x| < ε := by
  let I := Icc (t/2) (t+t/2)
  have hc : IsCompact (I ×ˢ (I ×ˢ Icc (0:ℝ) 1)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hs : I ×ˢ (I ×ˢ Icc (0:ℝ) 1) ⊆ clockBox :=
    fun _ hw => ⟨(half_pos ht).trans_le hw.1.1,
      (half_pos ht).trans_le hw.2.1.1,hw.2.2⟩
  have hu := hc.uniformContinuousOn_of_continuous ((show ContinuousOn
    (fun w : ℝ × ℝ × ℝ => q w.1 w.2.1 w.2.2) clockBox from hq).mono hs)
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp hu ε he
  refine ⟨min δ (t/2),lt_min hδ (half_pos ht),?_⟩
  intro a b x ha hb hx
  have hi (v : ℝ) (hv : |v-t| < min δ (t/2)) : v ∈ I := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (lt_min_iff.mp hv).2
    exact ⟨by linarith,by linarith⟩
  have hit : t ∈ I := ⟨by linarith,by linarith⟩
  have hd : dist (a,b,x) (t,t,x) < δ := by
    simp only [Prod.dist_eq,max_lt_iff,dist_self,Real.dist_eq]
    exact ⟨(lt_min_iff.mp ha).1,(lt_min_iff.mp hb).1,hδ⟩
  simpa only [Real.dist_eq] using hclose (a,b,x) ⟨hi _ ha,hi _ hb,hx⟩ (t,t,x) ⟨hit,hit,hx⟩ hd

#print axioms clock_rect_point
#print axioms clockCont.near

end
end Landau.Sharp
