module

public import Landau.PlaneMoments

@[expose] public section

/-! The E block need not be positive semidefinite. Only a one-sided
bound on its off-diagonal entry is available. -/

noncomputable section
namespace Landau.Plane

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A two-by-two matrix whose quadratic form is nonnegative on the first quadrant. -/
structure OneSided (G : Sym2) : Prop where
  left : 0 ≤ G.g11
  right : 0 ≤ G.g22
  neg_sq : G.g12 ≤ 0 → G.g12^2 ≤ G.g11 * G.g22

theorem OneSided.trace_nonneg {G : Sym2} (hg : OneSided G)
    (P : Sym2) (hp : 0 ≤ P.g11) (hq : 0 ≤ P.g12) (hr : 0 ≤ P.g22)
    (hdet : P.g12^2 ≤ P.g11 * P.g22) : 0 ≤ P.tracePair G := by
  have hl := hg.left
  have hu := hg.right
  unfold Sym2.tracePair
  rcases le_total 0 G.g12 with h|h
  · positivity
  · have hsq := mul_le_mul hdet (hg.neg_sq h) (sq_nonneg _) (mul_nonneg hp hr)
    have h₁ : 0 ≤ P.g11 * G.g11 + P.g22 * G.g22 := by positivity
    have h₂ : (2 * P.g12 * G.g12)^2 ≤ (P.g11 * G.g11 + P.g22 * G.g22)^2 := by
      linarith only [hsq, sq_nonneg (P.g11 * G.g11 - P.g22 * G.g22)]
    have h₃ : |2 * P.g12 * G.g12| ≤ P.g11 * G.g11 + P.g22 * G.g22 :=
      (sq_le_sq.mp h₂).trans_eq (abs_of_nonneg h₁)
    linarith only [(abs_le.mp h₃).1]

namespace Moments

/-- The two assertions of (13), stated in unscaled moment variables. -/
def Spectral (m : Moments) : Prop :=
  0 ≤ m.angularGap ∧ |m.delta| ≤ m.mixedGrad / 2 + Real.sqrt (m.lap * m.angularGap / 6)

variable {m : Moments} {a : ℝ}

theorem Cone.oneSided (h : m.Cone a) (ha : 0 < a) (ha' : a ≤ 1)
    (hs : m.Spectral) : OneSided (m.GE a) := by
  obtain ⟨hl,hm⟩ := h.lap_bound ha ha'
  have hb : 0 ≤ m.bar a := le_trans (by positivity) hm
  obtain ⟨hg,hf⟩ := hs
  have hn := sub_nonneg.mpr ha'
  refine ⟨by dsimp [GE]; positivity, by dsimp [GE]; positivity, ?_⟩
  dsimp [GE]
  intro hneg
  have hd : m.delta - m.mixedGrad/2 ≤ Real.sqrt (m.lap * m.angularGap / 6) :=
    by linarith only [le_abs_self m.delta, hf]
  have h₀ : 0 ≤ (1-a)*a^3*(m.delta - m.mixedGrad/2) := by linarith only [hneg]
  have hsq := pow_le_pow_left₀ h₀
    (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (1-a)*a^3)) 2
  rw [mul_pow ((1-a)*a^3) (Real.sqrt _) 2, Real.sq_sqrt (by positivity)] at hsq
  have hm' := mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ (1-a)^2 * a^2 * m.angularGap)
  linarith only [hsq,hm']

end Moments

def PE0 : Sym2 := ⟨576, 664, 768⟩
def PE1 : Sym2 := ⟨1152, 984, 1536⟩
def PE2 : Sym2 := ⟨576, 320, 180⟩

theorem PE0_nonneg (G : Sym2) (h : OneSided G) : 0 ≤ PE0.tracePair G :=
  h.trace_nonneg PE0 (by norm_num [PE0]) (by norm_num [PE0])
    (by norm_num [PE0]) (by norm_num [PE0])

theorem PE1_nonneg (G : Sym2) (h : OneSided G) : 0 ≤ PE1.tracePair G :=
  h.trace_nonneg PE1 (by norm_num [PE1]) (by norm_num [PE1])
    (by norm_num [PE1]) (by norm_num [PE1])

theorem PE2_nonneg (G : Sym2) (h : OneSided G) : 0 ≤ PE2.tracePair G :=
  h.trace_nonneg PE2 (by norm_num [PE2]) (by norm_num [PE2])
    (by norm_num [PE2]) (by norm_num [PE2])

end Landau.Plane
