module

public import NewBounds.Planar.Jensen

@[expose] public section

namespace Landau.Plane.Moments
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

open Landau.Plane

def meanA (m : Moments) (a : ℝ) : Fin 7 → ℝ :=
  ![1-a, 1-a^2*m.I1, 1-a*m.I2, -(1-a)*a*m.J,
    (1-a)*a^2*m.I1, (1-a)*a*m.I2, a*m.J]

def rankOne7 (v : Fin 7 → ℝ) : Sym7 :=
  ⟨v 0*v 0, v 0*v 1, v 0*v 2, v 0*v 3, v 0*v 4, v 0*v 5, v 0*v 6,
   v 1*v 1, v 1*v 2, v 1*v 3, v 1*v 4, v 1*v 5, v 1*v 6,
   v 2*v 2, v 2*v 3, v 2*v 4, v 2*v 5, v 2*v 6,
   v 3*v 3, v 3*v 4, v 3*v 5, v 3*v 6,
   v 4*v 4, v 4*v 5, v 4*v 6,
   v 5*v 5, v 5*v 6, v 6*v 6⟩

def sub7 (G H : Sym7) : Sym7 :=
  ⟨G.g11-H.g11, G.g12-H.g12, G.g13-H.g13, G.g14-H.g14,
   G.g15-H.g15, G.g16-H.g16, G.g17-H.g17,
   G.g22-H.g22, G.g23-H.g23, G.g24-H.g24, G.g25-H.g25,
   G.g26-H.g26, G.g27-H.g27,
   G.g33-H.g33, G.g34-H.g34, G.g35-H.g35, G.g36-H.g36, G.g37-H.g37,
   G.g44-H.g44, G.g45-H.g45, G.g46-H.g46, G.g47-H.g47,
   G.g55-H.g55, G.g56-H.g56, G.g57-H.g57,
   G.g66-H.g66, G.g67-H.g67, G.g77-H.g77⟩

def covA (m : Moments) (a : ℝ) : Sym7 :=
  sub7 (m.GA a) (rankOne7 (meanA m a))

theorem covA_psd {m : Moments} {a : ℝ} (h : m.Cone a) : (covA m a).PSD := by
  intro x1 x2 x3 x4 x5 x6 x7
  have hraw := h.qa
    ((1-a)*x1+x2+x3 - ( (1-a)*x1 + (1-a^2*m.I1)*x2 + (1-a*m.I2)*x3 -
        (1-a)*a*m.J*x4 + (1-a)*a^2*m.I1*x5 + (1-a)*a*m.I2*x6 + a*m.J*x7))
    (a^2*x2) (a*x3) ((1-a)*a*x4)
    ((1-a)*a^2*x5) ((1-a)*a*x6) (a*x7)
  calc
    0 ≤ m.rawA.quad
        ((1-a)*x1+x2+x3 - ( (1-a)*x1 + (1-a^2*m.I1)*x2 + (1-a*m.I2)*x3 -
          (1-a)*a*m.J*x4 + (1-a)*a^2*m.I1*x5 + (1-a)*a*m.I2*x6 + a*m.J*x7))
        (a^2*x2) (a*x3) ((1-a)*a*x4)
        ((1-a)*a^2*x5) ((1-a)*a*x6) (a*x7) := hraw
    _ = (covA m a).quad x1 x2 x3 x4 x5 x6 x7 := by
      dsimp [covA, sub7, rankOne7, meanA, Sym7.quad, Moments.GA, Moments.rawA]
      ring

theorem tracePair_cov_decomp (P : Sym7) (m : Moments) (a : ℝ) :
    P.tracePair (m.GA a) = P.tracePair (covA m a) + P.quad
      (meanA m a 0) (meanA m a 1) (meanA m a 2) (meanA m a 3)
      (meanA m a 4) (meanA m a 5) (meanA m a 6) := by
  dsimp [covA, sub7, rankOne7, Sym7.tracePair, Sym7.quad]
  ring

theorem enhanced_pointwise (m : Moments) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    4 * (a * m.prod a)^2 ≤
      9 * (a^2 * PA0.quad (meanA m a 0) (meanA m a 1) (meanA m a 2)
            (meanA m a 3) (meanA m a 4) (meanA m a 5) (meanA m a 6) +
          a*(1-a) * PA1.quad (meanA m a 0) (meanA m a 1) (meanA m a 2)
            (meanA m a 3) (meanA m a 4) (meanA m a 5) (meanA m a 6) +
          (1-a)^2 * PA2.quad (meanA m a 0) (meanA m a 1) (meanA m a 2)
            (meanA m a 3) (meanA m a 4) (meanA m a 5) (meanA m a 6)) := by
  have hp := enhancedF_psd ha ha' (a^2*m.I1) (a*m.I2) (a*m.J) 1
  have heq :
      (enhancedF a).quad (a^2*m.I1) (a*m.I2) (a*m.J) 1 =
      9 * (a^2 * PA0.quad (meanA m a 0) (meanA m a 1) (meanA m a 2)
            (meanA m a 3) (meanA m a 4) (meanA m a 5) (meanA m a 6) +
          a*(1-a) * PA1.quad (meanA m a 0) (meanA m a 1) (meanA m a 2)
            (meanA m a 3) (meanA m a 4) (meanA m a 5) (meanA m a 6) +
          (1-a)^2 * PA2.quad (meanA m a 0) (meanA m a 1) (meanA m a 2)
            (meanA m a 3) (meanA m a 4) (meanA m a 5) (meanA m a 6)) -
        4 * (a * m.prod a)^2 := by
    dsimp [enhancedF, meanA, PA0, PA1, PA2, Sym7.quad, Sym4.quad, Moments.prod]
    ring
  have hpos := hp
  rw [heq] at hpos
  linarith

theorem Cone.enhanced_PA_bound {m : Moments} {a : ℝ} (h : m.Cone a)
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    4 * (a * m.prod a)^2 ≤
      9 * (a^2 * PA0.tracePair (m.GA a) +
          a*(1-a) * PA1.tracePair (m.GA a) +
          (1-a)^2 * PA2.tracePair (m.GA a)) := by
  have hcov := covA_psd h
  have h0 := PA0_nonneg _ hcov
  have h1 := PA1_nonneg _ hcov
  have h2 := PA2_nonneg _ hcov
  have hσ : 0 ≤ 1-a := sub_nonneg.mpr ha'
  have hcov' : 0 ≤ a^2 * PA0.tracePair (covA m a) +
      a*(1-a) * PA1.tracePair (covA m a) +
      (1-a)^2 * PA2.tracePair (covA m a) := by positivity
  have hp := enhanced_pointwise m a ha ha'
  have hsplit :
      a^2 * PA0.tracePair (m.GA a) + a*(1-a) * PA1.tracePair (m.GA a) +
        (1-a)^2 * PA2.tracePair (m.GA a) =
      (a^2 * PA0.tracePair (covA m a) + a*(1-a) * PA1.tracePair (covA m a) +
        (1-a)^2 * PA2.tracePair (covA m a)) +
      (a^2 * PA0.quad (meanA m a 0) (meanA m a 1) (meanA m a 2)
            (meanA m a 3) (meanA m a 4) (meanA m a 5) (meanA m a 6) +
        a*(1-a) * PA1.quad (meanA m a 0) (meanA m a 1) (meanA m a 2)
            (meanA m a 3) (meanA m a 4) (meanA m a 5) (meanA m a 6) +
        (1-a)^2 * PA2.quad (meanA m a 0) (meanA m a 1) (meanA m a 2)
            (meanA m a 3) (meanA m a 4) (meanA m a 5) (meanA m a 6)) := by
    rw [tracePair_cov_decomp, tracePair_cov_decomp, tracePair_cov_decomp]
    ring
  linarith [hcov', hp, hsplit]

theorem Cone.levels_except_PA {m : Moments} {a : ℝ} (h : m.Cone a)
    (ha : 0 < a) (ha' : a ≤ 1) (hs : m.Spectral) :
    0 ≤ m.level0 a - PA0.tracePair (m.GA a) ∧
    0 ≤ m.level1 a - PA1.tracePair (m.GA a) ∧
    0 ≤ m.level2 a - PA2.tracePair (m.GA a) := by
  have hB := h.GB_psd ha
  have hC := h.GC_psd ha
  have hD := h.GD_psd
  have hE := h.oneSided ha ha' hs
  have hu := h.gu_nonneg ha ha'
  have hb0 := PB0_nonneg _ hB
  have hb1 := PB1_nonneg _ hB
  have hb2 := PB2_nonneg _ hB
  have hc0 := PC0_nonneg _ hC
  have hc1 := PC1_nonneg _ hC
  have hc2 := PC2_nonneg _ hC
  have hd0 := PD0_nonneg _ hD
  have hd1 := PD1_nonneg _ hD
  have hd2 := PD2_nonneg _ hD
  have he0 := PE0_nonneg _ hE
  have he1 := PE1_nonneg _ hE
  have he2 := PE2_nonneg _ hE
  refine ⟨?_, ?_, ?_⟩
  · unfold level0
    linarith [hb0, hc0, hd0, he0, hu]
  · unfold level1
    linarith [hb1, hc1, hd1, he1, hu]
  · unfold level2
    linarith [hb2, hc2, hd2, he2, hu]

theorem Cone.enhanced_certificate_bound {m : Moments} {a : ℝ}
    (h : m.Cone a) (ha : 0 < a) (ha' : a ≤ 1) (hs : m.Spectral) :
    (31 / 9 : ℝ) * a^2 * (m.prod a)^2 + 3*(1-a)^2 ≤ m.certificate a := by
  obtain ⟨hr0, hr1, hr2⟩ := h.levels_except_PA ha ha' hs
  have hr : 0 ≤ a^2 * (m.level0 a - PA0.tracePair (m.GA a)) +
      a*(1-a) * (m.level1 a - PA1.tracePair (m.GA a)) +
      (1-a)^2 * (m.level2 a - PA2.tracePair (m.GA a)) := by
    have hsigma : 0 ≤ 1-a := sub_nonneg.mpr ha'
    positivity
  have hpa := h.enhanced_PA_bound ha.le ha'
  have hj := h.jensen
  have hconst : 27*(1-a)^2 ≤
      36*((a^2 + a*(1-a) + (1-a)^2)*(1-a)^2) := by
    nlinarith [sq_nonneg ((2*a-1)*(1-a))]
  unfold certificate
  nlinarith [hr, hpa, hj, hconst]

/-- The sharpened planar static bound, including the full anisotropy remainder. -/
theorem Cone.enhanced_planar_static {m : Moments} {a : ℝ}
    (h : m.Cone a) (ha : 0 < a) (ha' : a ≤ 1) (hs : m.Spectral) :
    m.phi a + 2 * m.prod a + (31 / 3456 : ℝ) * (m.prod a)^2 ≤
      -((1-a)/a)^2 / 128 := by
  have hc := h.enhanced_certificate_bound ha ha' hs
  rw [← exact_identity] at hc
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hmain :
      768 * a^2 * (m.phi a + 2 * m.prod a + (31 / 3456 : ℝ) * (m.prod a)^2)
        ≤ -6 * (1-a)^2 := by
    nlinarith [hc]
  have hratio : 768 * a^2 * (-((1-a)/a)^2 / 128) = -6 * (1-a)^2 := by
    field_simp [ha0]
    ring
  rw [← hratio] at hmain
  have hscale : 0 < 768 * a^2 := by positivity
  by_contra hn
  have hlt : -((1-a)/a)^2 / 128 <
      m.phi a + 2 * m.prod a + (31 / 3456 : ℝ) * (m.prod a)^2 := lt_of_not_ge hn
  have hcontra := mul_lt_mul_of_pos_left hlt hscale
  linarith

end
end Landau.Plane.Moments
