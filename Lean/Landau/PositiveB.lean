module

public import Landau.Quadratics

@[expose] public section

/-! Trace positivity for the three B blocks of Appendix A. -/

noncomputable section
namespace Landau.Plane

set_option autoImplicit false
set_option maxHeartbeats 2500000

def PB0 : Sym3 := ⟨136, -451, -27, 1536, 89, 6⟩

/-- An exact rational decomposition, checked after expansion by the kernel. -/
theorem PB0_nonneg (G : Sym3) (h : G.PSD) : 0 ≤ PB0.tracePair G := by
  have h0 := h 136 (-451) (-27)
  have h1 := h 0 5495 (-73)
  have h2 := h 0 0 1
  calc
    0 ≤ (1 / 136 : ℝ) * G.quad 136 (-451) (-27) +
        (1 / 747320 : ℝ) * G.quad 0 5495 (-73) +
        (3476 / 5495 : ℝ) * G.quad 0 0 1 := by positivity
    _ = PB0.tracePair G := by
      unfold PB0 Sym3.tracePair Sym3.quad
      dsimp only
      ring

def PB1 : Sym3 := ⟨684, -1807, -161, 4786, 427, 40⟩

/-- An exact rational decomposition, checked after expansion by the kernel. -/
theorem PB1_nonneg (G : Sym3) (h : G.PSD) : 0 ≤ PB1.tracePair G := by
  have h0 := h 684 (-1807) (-161)
  have h1 := h 0 8375 1141
  have h2 := h 0 0 1
  calc
    0 ≤ (1 / 684 : ℝ) * G.quad 684 (-1807) (-161) +
        (1 / 5728500 : ℝ) * G.quad 0 8375 1141 +
        (15716 / 8375 : ℝ) * G.quad 0 0 1 := by positivity
    _ = PB1.tracePair G := by
      unfold PB1 Sym3.tracePair Sym3.quad
      dsimp only
      ring

def PB2 : Sym3 := ⟨748, -1676, -188, 3764, 422, 50⟩

/-- An exact rational decomposition, checked after expansion by the kernel. -/
theorem PB2_nonneg (G : Sym3) (h : G.PSD) : 0 ≤ PB2.tracePair G := by
  have h0 := h 187 (-419) (-47)
  have h1 := h 0 812 71
  have h2 := h 0 0 1
  calc
    0 ≤ (4 / 187 : ℝ) * G.quad 187 (-419) (-47) +
        (1 / 75922 : ℝ) * G.quad 0 812 71 +
        (1089 / 406 : ℝ) * G.quad 0 0 1 := by positivity
    _ = PB2.tracePair G := by
      unfold PB2 Sym3.tracePair Sym3.quad
      dsimp only
      ring

end Landau.Plane
