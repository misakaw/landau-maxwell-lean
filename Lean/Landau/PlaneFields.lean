module

public import Landau.Gram
public import Landau.PlaneCertificate

@[expose] public section

/-!
# The twenty moments from a weighted real inner-product space

An application takes E = L²(f dv). Fields ending in "sq" and the mixed
products are retained as separate L² vectors. This avoids ever assuming
that the whole space is closed under multiplication.
-/

namespace Landau.Plane
noncomputable section
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000

structure Fields (E : Type*) where
  one : E
  v1 : E
  v2 : E
  p1 : E
  p2 : E
  F : E
  h1 : E
  h2 : E
  k : E
  omega : E
  F1 : E
  F2 : E
  p1sq : E
  p2sq : E
  Fsq : E
  p12 : E
  p1F : E
  p2F : E

namespace Fields
variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (x : Fields E) (a : ℝ)

def moments : Moments where
  I1 := ⟪x.p1,x.p1⟫
  I2 := ⟪x.p2,x.p2⟫
  J := ⟪x.F,x.F⟫
  Z := ⟪x.p2,x.F1⟫
  mu := (⟪x.v2,x.F1⟫ + ⟪x.v1,x.F2⟫) / 2
  H1 := ⟪x.h1,x.h1⟫
  H2 := ⟪x.h2,x.h2⟫
  W := ⟪x.omega,x.omega⟫
  N := ⟪x.k,x.k⟫
  C := ⟪x.k,x.p12⟫
  M := ⟪x.p12,x.p12⟫
  P1 := ⟪x.p1sq,x.p1sq⟫
  P2 := ⟪x.p2sq,x.p2sq⟫
  R := ⟪x.Fsq,x.Fsq⟫
  U1 := ⟪x.p1F,x.p1F⟫
  U2 := ⟪x.p2F,x.p2F⟫
  D1 := ⟪x.h1,x.Fsq⟫
  D2 := ⟪x.h2,x.Fsq⟫
  L1 := ⟪x.F1,x.F1⟫
  L2 := ⟪x.F2,x.F2⟫

/-- Identities that involve multiplication only, together with the normalization. -/
structure Products : Prop where
  unit : ⟪x.one,x.one⟫ = 1
  temp1 : ⟪x.v1,x.v1⟫ = 2-a
  temp2 : ⟪x.v2,x.v2⟫ = a
  p1 : ⟪x.one,x.p1sq⟫ = ⟪x.p1,x.p1⟫
  p2 : ⟪x.one,x.p2sq⟫ = ⟪x.p2,x.p2⟫
  ff : ⟪x.one,x.Fsq⟫ = ⟪x.F,x.F⟫
  m : ⟪x.p1sq,x.p2sq⟫ = ⟪x.p12,x.p12⟫
  u1 : ⟪x.p1sq,x.Fsq⟫ = ⟪x.p1F,x.p1F⟫
  u2 : ⟪x.p2sq,x.Fsq⟫ = ⟪x.p2F,x.p2F⟫
  s1 : ⟪x.p2,x.p1F⟫ = ⟪x.F,x.p12⟫
  s2 : ⟪x.p1,x.p2F⟫ = ⟪x.F,x.p12⟫

/-- Expanded divergence integrals in the plane. The commutator signs
correspond to L = v₁∂₂ − v₂∂₁. -/
structure Parts : Prop where
  vp1 : ⟪x.v1,x.p1⟫ + 1 = 0
  vp2 : ⟪x.v2,x.p2⟫ + 1 = 0
  h1 : ⟪x.one,x.h1⟫ + ⟪x.p1,x.p1⟫ = 0
  h2 : ⟪x.one,x.h2⟫ + ⟪x.p2,x.p2⟫ = 0
  w : ⟪x.one,x.omega⟫ + ⟪x.F,x.F⟫ = 0
  rot : ⟪x.one,x.omega⟫ = ⟪x.v1,x.F2⟫ - ⟪x.v2,x.F1⟫
  z1 : ⟪x.p2,x.F1⟫ + ⟪x.F,x.k⟫ + ⟪x.F,x.p12⟫ = 0
  z2 : ⟪x.p1,x.F2⟫ + ⟪x.F,x.k⟫ + ⟪x.F,x.p12⟫ = 0
  zL : ⟪x.p2,x.F1⟫ + ⟪x.p1,x.F2⟫ + ⟪x.p1,x.p1⟫ - ⟪x.p2,x.p2⟫ + ⟪x.F,x.p12⟫ = 0
  v1 : ⟪x.v2,x.F1⟫ + ⟪x.v2,x.p1F⟫ = 0
  v2 : ⟪x.v1,x.F2⟫ + ⟪x.v1,x.p2F⟫ = 0
  cube1 : 3*⟪x.h1,x.p1sq⟫ + ⟪x.p1sq,x.p1sq⟫ = 0
  cube2 : 3*⟪x.h2,x.p2sq⟫ + ⟪x.p2sq,x.p2sq⟫ = 0
  cubeF : 3*⟪x.omega,x.Fsq⟫ + ⟪x.Fsq,x.Fsq⟫ = 0
  cross1 : ⟪x.h1,x.p2sq⟫ + 2*⟪x.k,x.p12⟫ + ⟪x.p12,x.p12⟫ = 0
  cross2 : ⟪x.h2,x.p1sq⟫ + 2*⟪x.k,x.p12⟫ + ⟪x.p12,x.p12⟫ = 0
  f1 : ⟪x.h1,x.Fsq⟫ + 2*⟪x.F1,x.p1F⟫ + ⟪x.p1F,x.p1F⟫ = 0
  f2 : ⟪x.h2,x.Fsq⟫ + 2*⟪x.F2,x.p2F⟫ + ⟪x.p2F,x.p2F⟫ = 0
  wp1 : ⟪x.omega,x.p1sq⟫ + 2*⟪x.F1,x.p1F⟫ - 2*⟪x.F,x.p12⟫ + ⟪x.p1F,x.p1F⟫ = 0
  wp2 : ⟪x.omega,x.p2sq⟫ + 2*⟪x.F2,x.p2F⟫ + 2*⟪x.F,x.p12⟫ + ⟪x.p2F,x.p2F⟫ = 0
  det : ⟪x.h1,x.h2⟫ - ⟪x.k,x.k⟫ + ⟪x.h2,x.p1sq⟫ - ⟪x.k,x.p12⟫ = 0
  comm1 : ⟪x.h1,x.omega⟫ + ⟪x.omega,x.p1sq⟫ + (⟪x.h1,x.Fsq⟫ + ⟪x.p1F,x.p1F⟫)/2 =
    ⟪x.F1,x.F1⟫ - ⟪x.p2,x.F1⟫ - ⟪x.p1,x.F2⟫
  comm2 : ⟪x.h2,x.omega⟫ + ⟪x.omega,x.p2sq⟫ + (⟪x.h2,x.Fsq⟫ + ⟪x.p2F,x.p2F⟫)/2 =
    ⟪x.F2,x.F2⟫ + ⟪x.p2,x.F1⟫ + ⟪x.p1,x.F2⟫

variable {x a}

theorem Parts.symmetry (h : x.Parts) : ⟪x.p1,x.F2⟫ = ⟪x.p2,x.F1⟫ := by
  linarith only [h.z1,h.z2]

theorem Parts.third (h : x.Parts) : ⟪x.F,x.p12⟫ = x.moments.S := by
  dsimp [Moments.S, Moments.delta, moments]
  linarith only [h.zL,h.symmetry]

theorem Parts.entry16 (h : x.Parts) :
    ⟪x.h1,x.h2⟫ = x.moments.N + 3*x.moments.C + x.moments.M ∧
    ⟪x.h1,x.omega⟫ = x.moments.w1 ∧ ⟪x.h2,x.omega⟫ = x.moments.w2 := by
  refine ⟨?_,?_,?_⟩
  · dsimp only [moments]
    linarith only [h.det,h.cross2]
  · have h₁ := h.wp1
    rw [h.third] at h₁
    unfold Moments.w1
    change ⟪x.h1,x.omega⟫ = ⟪x.F1,x.F1⟫ - 2*⟪x.p2,x.F1⟫ - 3*⟪x.h1,x.Fsq⟫/2 -
      2*x.moments.S - ⟪x.p1F,x.p1F⟫/2
    linarith only [h.comm1, h.symmetry, h.f1, h₁]
  · have h₂ := h.wp2
    rw [h.third] at h₂
    unfold Moments.w2
    change ⟪x.h2,x.omega⟫ = ⟪x.F2,x.F2⟫ + 2*⟪x.p2,x.F1⟫ - 3*⟪x.h2,x.Fsq⟫/2 +
      2*x.moments.S - ⟪x.p2F,x.p2F⟫/2
    linarith only [h.comm2, h.symmetry, h.f2, h₂]

theorem gram_A (p : x.Products a) (h : x.Parts) :
    x.moments.rawA = gram7 x.one x.h1 x.h2 x.omega x.p1sq x.p2sq x.Fsq := by
  obtain ⟨h₁,h₂,h₃⟩ := h.entry16
  have hs₁ := h.wp1
  have hs₂ := h.wp2
  rw [h.third] at hs₁ hs₂
  unfold Moments.rawA gram7
  rw [p.unit,p.p1,p.p2,p.ff,p.m,p.u1,p.u2,h₁,h₂,h₃]
  congr 1 <;> dsimp only [moments] at * <;>
    linarith only [h.h1,h.h2,h.w,h.cube1,h.cube2,h.cubeF,h.cross1,h.cross2,h.f1,h.f2,hs₁,hs₂]

theorem gram_B (h : x.Parts) :
    x.moments.rawB = gram3 x.F x.k x.p12 := by
  unfold Moments.rawB gram3
  rw [h.third]
  congr 1
  dsimp [Moments.delta,moments]
  linarith only [h.z1,h.zL,h.symmetry]

theorem gram_C (p : x.Products a) (h : x.Parts) :
    x.moments.rawC a = gram4 x.v2 x.p2 x.F1 x.p1F := by
  unfold Moments.rawC gram4
  rw [p.temp2,p.s1,h.third]
  congr 1 <;> (try dsimp only [Moments.m1, moments]) <;>
    linarith only [h.vp2,h.rot,h.w,h.v1,h.f1]

theorem gram_D (p : x.Products a) (h : x.Parts) :
    x.moments.rawD a = gram4 x.v1 x.p1 x.F2 x.p2F := by
  unfold Moments.rawD gram4
  rw [p.temp1,p.s2,h.third,h.symmetry]
  congr 1 <;> (try dsimp only [Moments.m2, moments]) <;>
    linarith only [h.vp1,h.rot,h.w,h.v2,h.f2]

theorem cone (p : x.Products a) (h : x.Parts) : x.moments.Cone a := by
  constructor
  · rw [gram_A p h]
    exact gram7_psd _ _ _ _ _ _ _
  · rw [gram_B h]
    exact gram3_psd _ _ _
  · rw [gram_C p h]
    exact gram4_psd _ _ _ _
  · rw [gram_D p h]
    exact gram4_psd _ _ _ _

/-- The planar bound now follows from the differential identities and (13),
with no separate matrix hypotheses. -/
theorem static_bound (p : x.Products a) (h : x.Parts) (ha : 0 < a) (ha' : a ≤ 1)
    (hf : x.moments.Spectral) :
    x.moments.phi a + 2*x.moments.prod a ≤
      -(x.moments.prod a)^2/128 - ((1-a)/a)^2/128 :=
  Moments.planar_static (cone p h) ha ha' hf

end Fields
end
end Landau.Plane
