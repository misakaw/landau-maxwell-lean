module

public import Landau.Quadratics

@[expose] public section

/-! Trace positivity for the three C blocks of Appendix A. -/

noncomputable section
namespace Landau.Plane

set_option autoImplicit false
set_option maxHeartbeats 2500000

def PC0 : Sym4 := ⟨8429, 8182, -156, 496, 8932, 1076, 591, 1536, 125, 44⟩

/-- An exact rational decomposition, checked after expansion by the kernel. -/
theorem PC0_nonneg (G : Sym4) (h : G.PSD) : 0 ≤ PC0.tracePair G := by
  have h0 := h 8429 8182 (-156) 496
  have h1 := h 0 8342704 10345996 923267
  have h2 := h 0 0 22833676 (-3455633)
  have h3 := h 0 0 0 1
  calc
    0 ≤ (1 / 8429 : ℝ) * G.quad 8429 8182 (-156) 496 +
        (1 / 70320652016 : ℝ) * G.quad 0 8342704 10345996 923267 +
        (1 / 47623650024976 : ℝ) * G.quad 0 0 22833676 (-3455633) +
        (27862461 / 11416838 : ℝ) * G.quad 0 0 0 1 := by positivity
    _ = PC0.tracePair G := by
      unfold PC0 Sym4.tracePair Sym4.quad
      dsimp only
      ring

def PC1 : Sym4 := ⟨11850, 11573, 37, 1045, 13789, 2772, 1318, 3014, 331, 130⟩

/-- An exact rational decomposition, checked after expansion by the kernel. -/
theorem PC1_nonneg (G : Sym4) (h : G.PSD) : 0 ≤ PC1.tracePair G := by
  have h0 := h 11850 11573 37 1045
  have h1 := h 0 29465321 32419999 3524515
  have h2 := h 0 0 36112099 4760968
  have h3 := h 0 0 0 1
  calc
    0 ≤ (1 / 11850 : ℝ) * G.quad 11850 11573 37 1045 +
        (1 / 349164053850 : ℝ) * G.quad 0 29465321 32419999 3524515 +
        (3 / 1064054589018779 : ℝ) * G.quad 0 0 36112099 4760968 +
        (79630603 / 36112099 : ℝ) * G.quad 0 0 0 1 := by positivity
    _ = PC1.tracePair G := by
      unfold PC1 Sym4.tracePair Sym4.quad
      dsimp only
      ring

def PC2 : Sym4 := ⟨4004, 3867, 230, 542, 5513, 2015, 667, 1824, 176, 86⟩

/-- An exact rational decomposition, checked after expansion by the kernel. -/
theorem PC2_nonneg (G : Sym4) (h : G.PSD) : 0 ≤ PC2.tracePair G := by
  have h0 := h 4004 3867 230 542
  have h1 := h 0 7120363 7178650 574754
  have h2 := h 0 0 5771453 260117
  have h3 := h 0 0 0 1
  calc
    0 ≤ (1 / 4004 : ℝ) * G.quad 4004 3867 230 542 +
        (1 / 28509933452 : ℝ) * G.quad 0 7120363 7178650 574754 +
        (4 / 41094840397439 : ℝ) * G.quad 0 0 5771453 260117 +
        (5995774 / 5771453 : ℝ) * G.quad 0 0 0 1 := by positivity
    _ = PC2.tracePair G := by
      unfold PC2 Sym4.tracePair Sym4.quad
      dsimp only
      ring

end Landau.Plane
