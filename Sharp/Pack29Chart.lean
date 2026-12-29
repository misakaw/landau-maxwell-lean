module
public import Sharp.Pack29Expr
public import Sharp.Digits28Calc
@[expose] public section
namespace Landau.Sharp.Digits.Vector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def image (s : Segment) (p : Exponent) (c : Radix) : Ratio :=
  ⟨(Value.num s.l).add ((Value.num s.r).mul (Value.basis c p)),p,s.d⟩

theorem image_ok (s : Segment) (p : Exponent) (c : Radix) (u : Point) :
    Value.Fits c u p (image s p c).v
      ((s.l:ℝ)+s.r*(u.x^p.1*u.y^p.2.1*u.z^p.2.2.1*u.w^p.2.2.2)) := by
  have hh := (Value.fits_num c u (0,0,0,0) s.r).mul (Value.fits_basis c u p)
  rw [show ((0,0,0,0):Exponent)+p = p from zero_add _] at hh
  exact (Value.fits_num c u p s.l).add hh

theorem image_x (s : Segment) (c : Radix) (u : Point) (hs : 0 < s.d) (hx : 0 ≤ u.x) :
    Ratio.Fits c u (image s e₁ c) (s.coord u.x) := by
  refine ⟨hs,?_⟩
  have hh := image_ok s e₁ c u
  simp only [image,den,e₁,pow_one,pow_zero,mul_one,Segment.coord,
    div_mul_cancel₀ _ (by positivity : (s.d:ℝ)*(1+u.x) ≠ 0)] at hh ⊢
  exact hh

theorem image_y (s : Segment) (c : Radix) (u : Point) (hs : 0 < s.d) (hx : 0 ≤ u.y) :
    Ratio.Fits c u (image s e₂ c) (s.coord u.y) := by
  refine ⟨hs,?_⟩
  have hh := image_ok s e₂ c u
  simp only [image,den,e₂,pow_one,pow_zero,mul_one,one_mul,Segment.coord,
    div_mul_cancel₀ _ (by positivity : (s.d:ℝ)*(1+u.y) ≠ 0)] at hh ⊢
  exact hh

theorem image_z (s : Segment) (c : Radix) (u : Point) (hs : 0 < s.d) (hx : 0 ≤ u.z) :
    Ratio.Fits c u (image s e₃ c) (s.coord u.z) := by
  refine ⟨hs,?_⟩
  have hh := image_ok s e₃ c u
  simp only [image,den,e₃,pow_one,pow_zero,mul_one,one_mul,Segment.coord,
    div_mul_cancel₀ _ (by positivity : (s.d:ℝ)*(1+u.z) ≠ 0)] at hh ⊢
  exact hh

theorem image_w (s : Segment) (c : Radix) (u : Point) (hs : 0 < s.d) (hx : 0 ≤ u.w) :
    Ratio.Fits c u (image s e₄ c) (s.coord u.w) := by
  refine ⟨hs,?_⟩
  have hh := image_ok s e₄ c u
  simp only [image,den,e₄,pow_one,pow_zero,mul_one,one_mul,Segment.coord,
    div_mul_cancel₀ _ (by positivity : (s.d:ℝ)*(1+u.w) ≠ 0)] at hh ⊢
  exact hh

def verify (c : Radix) (s t r l : Segment) (f : Expr) : Bool :=
  Ratio.accepts c (f.compile c (image s e₁ c) (image t e₂ c) (image r e₃ c) (image l e₄ c))

theorem nonneg_open {c : Radix} {s t r l : Segment} {f : Expr}
    (hs : 0 < s.d) (ht : 0 < t.d) (hr : 0 < r.d) (hl : 0 < l.d)
    (hv : verify c s t r l f = true) {x y z w : ℝ}
    (hx : x ∈ Set.Ico s.lo s.hi) (hy : y ∈ Set.Ico t.lo t.hi)
    (hz : z ∈ Set.Ico r.lo r.hi) (hw : w ∈ Set.Ico l.lo l.hi) :
    0 ≤ f.eval x y z w := by
  obtain ⟨a,ha,rfl⟩ := Segment.cover hs hx.1 hx.2
  obtain ⟨b,hb,rfl⟩ := Segment.cover ht hy.1 hy.2
  obtain ⟨d,hd,rfl⟩ := Segment.cover hr hz.1 hz.2
  obtain ⟨e,he,rfl⟩ := Segment.cover hl hw.1 hw.2
  let u : Point := ⟨a,b,d,e⟩
  have hh := f.sound (image_x s c u hs ha) (image_y t c u ht hb)
    (image_z r c u hr hd) (image_w l c u hl he)
  exact hh.nonneg ⟨ha,hb,hd,he⟩ hv

#print axioms nonneg_open

end
end Landau.Sharp.Digits.Vector
