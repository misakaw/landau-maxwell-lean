module

public import Landau.Quadratics

@[expose] public section

/-!
# The planar moment cone

The twenty fields below are the scalar moments in (14). We first work with
unscaled Gram matrices. All four positivity conditions will be obtained
from products in a real inner-product space. Scaling by congruence avoids
both a square root of the cold temperature and a removable pole at zero.
-/

noncomputable section
namespace Landau.Plane
set_option autoImplicit false
set_option maxHeartbeats 3000000

structure Moments where
  I1 : ℝ
  I2 : ℝ
  J : ℝ
  Z : ℝ
  mu : ℝ
  H1 : ℝ
  H2 : ℝ
  W : ℝ
  N : ℝ
  C : ℝ
  M : ℝ
  P1 : ℝ
  P2 : ℝ
  R : ℝ
  U1 : ℝ
  U2 : ℝ
  D1 : ℝ
  D2 : ℝ
  L1 : ℝ
  L2 : ℝ

namespace Moments

variable (m : Moments) (a : ℝ)

def delta := m.I1 - m.I2
def S := -m.delta - 2 * m.Z
def m1 := m.mu + m.J / 2
def m2 := m.mu - m.J / 2
def w1 := m.L1 - 2 * m.Z - 3 * m.D1 / 2 - 2 * m.S - m.U1 / 2
def w2 := m.L2 + 2 * m.Z - 3 * m.D2 / 2 + 2 * m.S - m.U2 / 2

/-- Fisher production in normalized principal coordinates. -/
def prod := m.J + a * m.I1 + (2 - a) * m.I2 - 2

/-- Formula (15). -/
def phi :=
  (2 + 10 * (1-a)) * m.I1 + (2 - 10 * (1-a)) * m.I2 - 8 * (1-a) * m.Z - 2 * m.W
  - 4 * (a * m.L1 + (2-a) * m.L2) - 2 * (a^2 * m.H1 + (2-a)^2 * m.H2 + 2*a*(2-a)*m.N)

def angularGap := m.W - m.J - m.R/12
def mixedGrad := m.L1 + m.L2 - (m.D1 + m.D2)/2 - (m.U1 + m.U2)/4
def pure1 := m.H1 - m.P1/12
def pure2 := m.H2 - m.P2/12
def cross := m.N + m.C + m.M/4
def lap := m.pure1 + m.pure2 + 2 * m.cross
def bar := a^4 * m.pure1 + a^2 * m.pure2 + 2*a^3 * m.cross

/-- The unscaled list is 1, h₁, h₂, ω, p₁², p₂², F². -/
def rawA : Sym7 :=
  ⟨1, -m.I1, -m.I2, -m.J, m.I1, m.I2, m.J,
   m.H1, m.N + 3*m.C + m.M, m.w1, -m.P1/3, -m.M - 2*m.C, m.D1,
   m.H2, m.w2, -m.M - 2*m.C, -m.P2/3, m.D2,
   m.W, m.D1 + 2*m.S, m.D2 - 2*m.S, -m.R/3,
   m.P1, m.M, m.U1,
   m.P2, m.U2,
   m.R⟩

/-- The unscaled list is F, k, p₁p₂. -/
def rawB : Sym3 :=
  ⟨m.J, m.delta + m.Z, m.S,
   m.N, m.C,
   m.M⟩

/-- The unscaled list is v₂, p₂, F₁, p₁F. -/
def rawC : Sym4 :=
  ⟨a, -1, m.m1, -m.m1,
   m.I2, m.Z, m.S,
   m.L1, -(m.D1 + m.U1)/2,
   m.U1⟩

/-- The unscaled list is v₁, p₁, F₂, p₂F. -/
def rawD : Sym4 :=
  ⟨2-a, -1, m.m2, -m.m2,
   m.I1, m.Z, m.S,
   m.L2, -(m.D2 + m.U2)/2,
   m.U2⟩

structure Cone : Prop where
  qa : m.rawA.PSD
  qb : m.rawB.PSD
  qc : (m.rawC a).PSD
  qd : (m.rawD a).PSD

def GA : Sym7 :=
  let s := 1-a
  ⟨s^2, s*(1-a^2*m.I1), s*(1-a*m.I2), -s^2*a*m.J,
   s^2*a^2*m.I1, s^2*a*m.I2, s*a*m.J,
   1-2*a^2*m.I1+a^4*m.H1, 1-a^2*m.I1-a*m.I2+a^3*(m.N+3*m.C+m.M),
   s*a*(-m.J+a^2*m.w1), s*a^2*(m.I1-a^2*m.P1/3),
   s*a*(m.I2-a^2*(m.M+2*m.C)), a*(m.J+a^2*m.D1),
   1-2*a*m.I2+a^2*m.H2, s*a*(-m.J+a*m.w2), s*a^2*(m.I1-a*(m.M+2*m.C)),
   s*a*(m.I2-a*m.P2/3), a*(m.J+a*m.D2),
   s^2*a^2*m.W, s^2*a^3*(m.D1+2*m.S), s^2*a^2*(m.D2-2*m.S), -s*a^2*m.R/3,
   s^2*a^4*m.P1, s^2*a^3*m.M, s*a^3*m.U1,
   s^2*a^2*m.P2, s*a^2*m.U2,
   a^2*m.R⟩

def GB : Sym3 :=
  let s := 1-a
  ⟨s^2*a*m.J, s*a^2*(m.delta+m.Z), s^2*a^2*m.S,
   a^3*m.N, s*a^3*m.C,
   s^2*a^3*m.M⟩

def GC : Sym4 :=
  let s := 1-a
  ⟨s^2, -s^2, s*a*m.m1, -s^2*a*m.m1,
   s^2*a*m.I2, s*a^2*m.Z, s^2*a^2*m.S,
   a^3*m.L1, -s*a^3*(m.D1+m.U1)/2,
   s^2*a^3*m.U1⟩

def GD : Sym4 :=
  let s := 1-a
  ⟨(2-a)*s^2, -s^2*a, s*a*m.m2, -s^2*a*m.m2,
   s^2*a^2*m.I1, s*a^2*m.Z, s^2*a^2*m.S,
   a^2*m.L2, -s*a^2*(m.D2+m.U2)/2,
   s^2*a^2*m.U2⟩

def GE : Sym2 :=
  ⟨(1-a)^2 * m.bar a / 6, (1-a) * a^3 * (m.mixedGrad/2 - m.delta), a^2 * m.angularGap⟩

def gu := (1-a)*(a*m.I2-1)
def rAr := (m.GA a).quad 3 (-1) (-(2-a)) 0 0 0 1

variable {m a}

theorem Cone.GA_psd (h : m.Cone a) : (m.GA a).PSD := by
  intro x₁ x₂ x₃ x₄ x₅ x₆ x₇
  calc
    0 ≤ m.rawA.quad ((1-a)*x₁+x₂+x₃) (a^2*x₂) (a*x₃)
        ((1-a)*a*x₄) ((1-a)*a^2*x₅) ((1-a)*a*x₆) (a*x₇) := h.qa _ _ _ _ _ _ _
    _ = _ := by dsimp [Sym7.quad, rawA, GA]; ring

theorem Cone.GB_psd (h : m.Cone a) (ha : 0 < a) : (m.GB a).PSD := by
  intro x₁ x₂ x₃
  calc
    0 ≤ a * m.rawB.quad ((1-a)*x₁) (a*x₂) ((1-a)*a*x₃) :=
      mul_nonneg ha.le (h.qb _ _ _)
    _ = _ := by dsimp [Sym3.quad, rawB, GB]; ring

theorem Cone.GC_psd (h : m.Cone a) (ha : 0 < a) : (m.GC a).PSD := by
  intro x₁ x₂ x₃ x₄
  apply (mul_le_mul_iff_right₀ ha).mp
  rw [mul_zero]
  calc
    0 ≤ (m.rawC a).quad ((1-a)*x₁) ((1-a)*a*x₂) (a^2*x₃) ((1-a)*a^2*x₄) := h.qc _ _ _ _
    _ = _ := by dsimp [Sym4.quad, rawC, GC]; ring

theorem Cone.GD_psd (h : m.Cone a) : (m.GD a).PSD := by
  intro x₁ x₂ x₃ x₄
  calc
    0 ≤ (m.rawD a).quad ((1-a)*x₁) ((1-a)*a*x₂) (a*x₃) ((1-a)*a*x₄) := h.qd _ _ _ _
    _ = _ := by dsimp [Sym4.quad, rawD, GD]; ring

theorem Cone.gu_nonneg (h : m.Cone a) (ha : 0 < a) (ha' : a ≤ 1) : 0 ≤ m.gu a := by
  apply mul_nonneg (sub_nonneg.mpr ha')
  apply (mul_le_mul_iff_right₀ ha).mp
  have h₀ := h.qc 1 a 0 0
  dsimp [Sym4.quad, rawC] at h₀
  linarith only [h₀]

/-- Jensen for the affine combination used in (19). -/
theorem Cone.jensen (h : m.Cone a) : a^2 * (m.prod a)^2 ≤ m.rAr a := by
  have h₀ := h.qa (-2*a - a*m.prod a) (-a^2) (-a*(2-a)) 0 0 0 a
  apply sub_nonneg.mp
  calc
    0 ≤ _ := h₀
    _ = _ := by dsimp [rawA, Sym7.quad, rAr, GA, prod]; ring

theorem Cone.derivative_sq (h : m.Cone a) :
    0 ≤ m.pure1 ∧ 0 ≤ m.pure2 ∧ 0 ≤ m.cross := by
  have h₁ := h.qa 0 1 0 0 (1/2) 0 0
  have h₂ := h.qa 0 0 1 0 0 (1/2) 0
  have h₃ := h.qb 0 1 (1/2)
  dsimp [rawA, rawB, Sym7.quad, Sym3.quad] at h₁ h₂ h₃
  refine ⟨?_, ?_, ?_⟩
  · unfold pure1
    linarith only [h₁]
  · unfold pure2
    linarith only [h₂]
  · unfold cross
    linarith only [h₃]

theorem Cone.lap_bound (h : m.Cone a) (ha : 0 < a) (ha' : a ≤ 1) :
    0 ≤ m.lap ∧ a^4 * m.lap ≤ m.bar a := by
  obtain ⟨h₁,h₂,h₃⟩ := h.derivative_sq
  constructor
  · unfold lap
    positivity
  · have u := mul_nonneg (mul_nonneg (sq_nonneg a) (sub_nonneg.mpr
        (pow_le_one₀ ha.le ha' (n := 2)))) h₂
    have v := mul_nonneg (mul_nonneg (pow_nonneg ha.le 3) (sub_nonneg.mpr ha')) h₃
    unfold lap bar
    linarith only [u,v]

end Moments
end Landau.Plane
