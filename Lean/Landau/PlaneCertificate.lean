module

public import Landau.PositiveA
public import Landau.PositiveB
public import Landau.PositiveC
public import Landau.PositiveD
public import Landau.PlaneGap

@[expose] public section

/-!
# Exact identity (19) and the planar estimate

All variables range over the reals. There is no interpolation grid,
rounding tolerance or external decision procedure in this proof.
-/
noncomputable section
namespace Landau.Plane.Moments

set_option autoImplicit false
set_option maxHeartbeats 2000000

variable (m : Moments) (a : ℝ)

/-- Level 0, with the v entry kept separate. -/
def level0 : ℝ :=
  PA0.tracePair (m.GA a) +
  PB0.tracePair (m.GB a) +
  PC0.tracePair (m.GC a) +
  PD0.tracePair (m.GD a) +
  PE0.tracePair (m.GE a) +
  4262 * m.gu a

/-- Level 1, with the v entry kept separate. -/
def level1 : ℝ :=
  PA1.tracePair (m.GA a) +
  PB1.tracePair (m.GB a) +
  PC1.tracePair (m.GC a) +
  PD1.tracePair (m.GD a) +
  PE1.tracePair (m.GE a) +
  2 * m.gu a

/-- Level 2, with the v entry kept separate. -/
def level2 : ℝ :=
  PA2.tracePair (m.GA a) +
  PB2.tracePair (m.GB a) +
  PC2.tracePair (m.GC a) +
  PD2.tracePair (m.GD a) +
  PE2.tracePair (m.GE a) +
  1 * m.gu a

def certificate :=
  3 * m.rAr a +
  a^2 * (m.level0 a + 4*(1-a)^2) +
  a*(1-a) * (m.level1 a + 4*(1-a)^2) +
  (1-a)^2 * (m.level2 a + 4*(1-a)^2)

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem exact_identity : 768 * a^2 * (-m.phi a / 2 - m.prod a) = m.certificate a := by
  dsimp [phi, prod, certificate, rAr, level0, level1, level2,
    PA0, PB0, PC0, PD0, PE0,
    PA1, PB1, PC1, PD1, PE1,
    PA2, PB2, PC2, PD2, PE2,
    Sym7.quad, Sym7.tracePair, Sym4.tracePair, Sym3.tracePair, Sym2.tracePair,
    GA, GB, GC, GD, GE, gu, angularGap, mixedGrad, bar, pure1, pure2, cross,
    w1, w2, m1, m2, S, delta]
  ring

variable {m a}

theorem Cone.levels (h : m.Cone a) (ha : 0 < a) (ha' : a ≤ 1) (hs : m.Spectral) :
    0 ≤ m.level0 a ∧ 0 ≤ m.level1 a ∧ 0 ≤ m.level2 a := by
  have hA := h.GA_psd
  have hB := h.GB_psd ha
  have hC := h.GC_psd ha
  have hD := h.GD_psd
  have hE := h.oneSided ha ha' hs
  have hu := h.gu_nonneg ha ha'
  refine ⟨?_, ?_, ?_⟩
  · unfold level0
    have hA0 := PA0_nonneg _ hA
    have hB0 := PB0_nonneg _ hB
    have hC0 := PC0_nonneg _ hC
    have hD0 := PD0_nonneg _ hD
    have hE0 := PE0_nonneg _ hE
    positivity
  · unfold level1
    have hA1 := PA1_nonneg _ hA
    have hB1 := PB1_nonneg _ hB
    have hC1 := PC1_nonneg _ hC
    have hD1 := PD1_nonneg _ hD
    have hE1 := PE1_nonneg _ hE
    positivity
  · unfold level2
    have hA2 := PA2_nonneg _ hA
    have hB2 := PB2_nonneg _ hB
    have hC2 := PC2_nonneg _ hC
    have hD2 := PD2_nonneg _ hD
    have hE2 := PE2_nonneg _ hE
    positivity

/-- A lower bound that retains both the production and temperature remainders. -/
theorem Cone.certificate_bound (h : m.Cone a) (ha : 0 < a) (ha' : a ≤ 1)
    (hs : m.Spectral) :
    3 * a^2 * (m.prod a)^2 + 3 * (1-a)^2 ≤ m.certificate a := by
  obtain ⟨h₀,h₁,h₂⟩ := h.levels ha ha' hs
  have hn := sub_nonneg.mpr ha'
  have hx := mul_nonneg (sq_nonneg a) h₀
  have hy := mul_nonneg (mul_nonneg ha.le hn) h₁
  have hz := mul_nonneg (sq_nonneg (1-a)) h₂
  unfold certificate
  linarith only [h.jensen, hx, hy, hz, sq_nonneg ((2*a-1)*(1-a))]

/-- (6) in dimension two, for every feasible moment tuple with (13). -/
theorem planar_static (h : m.Cone a) (ha : 0 < a) (ha' : a ≤ 1) (hs : m.Spectral) :
    m.phi a + 2 * m.prod a ≤ -(m.prod a)^2 / 128 - ((1-a)/a)^2 / 128 := by
  have hb := h.certificate_bound ha ha' hs
  rw [← exact_identity] at hb
  field_simp
  linarith only [hb]

end Landau.Plane.Moments
