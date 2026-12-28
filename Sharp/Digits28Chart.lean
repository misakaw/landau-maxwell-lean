module
public import Sharp.Digits28Expr
@[expose] public section
namespace Landau.Sharp.Digits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- The interval [l/d,r/d]. -/
structure Segment where
  l : ℕ
  r : ℕ
  d : ℕ

namespace Segment

def lo (s : Segment) : ℝ := (s.l:ℝ)/s.d
def hi (s : Segment) : ℝ := (s.r:ℝ)/s.d
def coord (s : Segment) (x : ℝ) := ((s.l:ℝ)+s.r*x)/((s.d:ℝ)*(1+x))

def first (s : Segment) (c : Config) : Form :=
  ⟨(Signed.num s.l).add ((Signed.num s.r).mul (Signed.u c)),1,0,s.d⟩

def second (s : Segment) (c : Config) : Form :=
  ⟨(Signed.num s.l).add ((Signed.num s.r).mul (Signed.v c)),0,1,s.d⟩

variable {s : Segment} {x y a : ℝ}

theorem cover (hs : 0 < s.d) (ha : s.lo ≤ a) (hb : a < s.hi) :
    ∃ u : ℝ, 0 ≤ u ∧ s.coord u = a := by
  have hp : 0 < (s.d:ℝ) := by positivity
  have h₁ := sub_nonneg.mpr ((div_le_iff₀ hp).mp ha)
  have h₂ := sub_pos.mpr ((lt_div_iff₀ hp).mp hb)
  have h₃ := div_nonneg h₁ h₂.le
  refine ⟨_,h₃,?_⟩
  rw [coord,div_eq_iff (by positivity)]
  field_simp
  ring

theorem first_ok (hs : 0 < s.d) (hx : 0 ≤ x) (y : ℝ) (c : Config) :
    Form.Fits c x y (s.first c) (s.coord x) := by
  refine ⟨hs,?_⟩
  have hv := (Signed.fits_num c x y 1 s.l).add
    ((Signed.fits_num c x y 0 s.r).mul (Signed.fits_u c x y))
  simp only [first,Form.den,pow_zero,pow_one,mul_one,coord,div_mul_cancel₀ _ (by positivity :
    (s.d:ℝ)*(1+x) ≠ 0)]
  exact hv

theorem second_ok (hs : 0 < s.d) (x : ℝ) (hy : 0 ≤ y) (c : Config) :
    Form.Fits c x y (s.second c) (s.coord y) := by
  refine ⟨hs,?_⟩
  have hv := (Signed.fits_num c x y 0 s.l).add
    ((Signed.fits_num c x y 0 s.r).mul (Signed.fits_v c x y))
  simp only [second,Form.den,pow_zero,pow_one,mul_one,coord,div_mul_cancel₀ _ (by positivity :
    (s.d:ℝ)*(1+y) ≠ 0)]
  exact hv

end Segment

def verify (c : Config) (s t : Segment) (f : Term) : Bool :=
  Form.accepts c (f.compile c (s.first c) (t.second c))

theorem nonneg_open {c : Config} {s t : Segment} {f : Term}
    (hs : 0 < s.d) (ht : 0 < t.d) (hv : verify c s t f = true)
    {x y : ℝ} (hl : s.lo ≤ x) (hu : x < s.hi) (ha : t.lo ≤ y) (hb : y < t.hi) :
    0 ≤ f.eval x y := by
  obtain ⟨u,hu',rfl⟩ := Segment.cover hs hl hu
  obtain ⟨v,hv',rfl⟩ := Segment.cover ht ha hb
  have he := f.sound (Segment.first_ok hs hu' v c) (Segment.second_ok ht u hv' c)
  exact he.nonneg hu' hv' hv

#print axioms nonneg_open

end
end Landau.Sharp.Digits
