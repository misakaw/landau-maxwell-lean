module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Landau.Sharp
open Set
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- One scalar propagation step. The unknown is the product s W(s),
so a nonzero finite limit for W at zero is permitted. -/
theorem slab (G G' : ℝ → ℝ) {a t w K b : ℝ}
    (ha : 0 ≤ a) (hat : a ≤ t) (hw : 0 ≤ w) (hb : 0 ≤ b)
    (hc : ContinuousOn G (Icc a t)) (hd : ∀ x ∈ Ioo a t, HasDerivAt G (G' x) x)
    (hi : G a ≤ a*w)
    (hs : ∀ x ∈ Ioo a t, G' x ≤ K - b * (G x / x)^2) :
    G t ≤ t*w + (t-a) * max (K-w-b*w^2) 0 := by
  let M := max (K-w-b*w^2) 0
  have hM : 0 ≤ M := le_max_right _ _
  by_cases he : G t ≤ t*w
  · exact he.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hat) hM))
  have hset : IsCompact {x ∈ Icc a t | G x ≤ x*w} :=
    isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_le hc (continuousOn_id.mul continuousOn_const))
      (fun _ h => h.1)
  obtain ⟨r, ⟨⟨har,hrt⟩,hr⟩,hrmax⟩ :=
    hset.exists_isMaxOn ⟨a, ⟨le_rfl,hat⟩,hi⟩ continuousOn_id
  have hrt' : r < t := lt_of_le_of_ne hrt (by rintro rfl; contradiction)
  have hsub : Icc r t ⊆ Icc a t := fun _ h => ⟨har.trans h.1,h.2⟩
  obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope G G' hrt' (hc.mono hsub)
    (fun x hx => hd x ⟨har.trans_lt hx.1,hx.2⟩)
  have hgt : w < G x / x := by
    rw [lt_div_iff₀ (ha.trans_lt (har.trans_lt hx.1)), mul_comm]
    by_contra! hn
    exact hx.1.not_ge (hrmax (show x ∈ {y ∈ Icc a t | G y ≤ y*w} from
      ⟨⟨har.trans hx.1.le,hx.2.le⟩,hn⟩))
  have hbound : G' x ≤ w + M := by
    have hsquare := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hw (hw.trans hgt.le)).mpr hgt.le) hb
    have hm : K-w-b*w^2 ≤ M := le_max_left _ _
    linarith only [hs x ⟨har.trans_lt hx.1,hx.2⟩, hsquare, hm]
  rw [hx', div_le_iff₀ (sub_pos.mpr hrt')] at hbound
  change G t ≤ t*w + (t-a)*M
  nlinarith only [hbound, hr, mul_le_mul_of_nonneg_right har hM]

/-- Late-time continuation once the source is at most 1 + 1/d. -/
theorem continue_cap (G G' : ℝ → ℝ) {a t b : ℝ}
    (ha : 0 ≤ a) (hat : a ≤ t) (hb : 0 ≤ b)
    (hc : ContinuousOn G (Icc a t)) (hd : ∀ x ∈ Ioo a t, HasDerivAt G (G' x) x)
    (hi : G a ≤ a)
    (hs : ∀ x ∈ Ioo a t, G' x ≤ 1+b - b * (G x / x)^2) : G t ≤ t := by
  simpa using slab G G' ha hat zero_le_one hb hc hd (by simpa) hs

#print axioms slab
#print axioms continue_cap
end Landau.Sharp
