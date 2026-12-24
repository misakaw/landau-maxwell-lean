module

public import Landau.Quadratics

@[expose] public section

/-! Trace positivity for the three D blocks of Appendix A. -/

noncomputable section
namespace Landau.Plane

set_option autoImplicit false
set_option maxHeartbeats 2500000

def PD0 : Sym4 := ⟨17, 152, 156, -20, 1464, 1497, -187, 1536, -188, 36⟩

/-- An exact rational decomposition, checked after expansion by the kernel. -/
theorem PD0_nonneg (G : Sym4) (h : G.PSD) : 0 ≤ PD0.tracePair G := by
  have h0 := h 17 152 156 (-20)
  have h1 := h 0 1784 1737 (-139)
  have h2 := h 0 0 8895 6227
  have h3 := h 0 0 0 1
  calc
    0 ≤ (1 / 17 : ℝ) * G.quad 17 152 156 (-20) +
        (1 / 30328 : ℝ) * G.quad 0 1784 1737 (-139) +
        (1 / 15868680 : ℝ) * G.quad 0 0 8895 6227 +
        (83524 / 8895 : ℝ) * G.quad 0 0 0 1 := by positivity
    _ = PD0.tracePair G := by
      unfold PD0 Sym4.tracePair Sym4.quad
      dsimp only
      ring

def PD1 : Sym4 := ⟨50, 418, 439, -85, 3596, 3775, -727, 3964, -763, 150⟩

/-- An exact rational decomposition, checked after expansion by the kernel. -/
theorem PD1_nonneg (G : Sym4) (h : G.PSD) : 0 ≤ PD1.tracePair G := by
  have h0 := h 50 418 439 (-85)
  have h1 := h 0 1269 1312 (-205)
  have h2 := h 0 0 2699 649
  have h3 := h 0 0 0 1
  calc
    0 ≤ (1 / 50 : ℝ) * G.quad 50 418 439 (-85) +
        (2 / 31725 : ℝ) * G.quad 0 1269 1312 (-205) +
        (1 / 6850062 : ℝ) * G.quad 0 0 2699 649 +
        (7528 / 2699 : ℝ) * G.quad 0 0 0 1 := by positivity
    _ = PD1.tracePair G := by
      unfold PD1 Sym4.tracePair Sym4.quad
      dsimp only
      ring

def PD2 : Sym4 := ⟨35, 265, 254, -58, 2094, 2001, -456, 1918, -429, 114⟩

/-- An exact rational decomposition, checked after expansion by the kernel. -/
theorem PD2_nonneg (G : Sym4) (h : G.PSD) : 0 ≤ PD2.tracePair G := by
  have h0 := h 35 265 254 (-58)
  have h1 := h 0 613 545 (-118)
  have h2 := h 0 0 16751 21153
  have h3 := h 0 0 0 1
  calc
    0 ≤ (1 / 35 : ℝ) * G.quad 35 265 254 (-58) +
        (1 / 4291 : ℝ) * G.quad 0 613 545 (-118) +
        (1 / 51341815 : ℝ) * G.quad 0 0 16751 21153 +
        (99261 / 16751 : ℝ) * G.quad 0 0 0 1 := by positivity
    _ = PD2.tracePair G := by
      unfold PD2 Sym4.tracePair Sym4.quad
      dsimp only
      ring

end Landau.Plane
