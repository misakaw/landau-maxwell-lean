module

public import Landau.FourierReflection

@[expose] public section

/-! Reduce all the noncentral edges to positive midpoints before
specializing the abstract sequences to their integral formulas. -/

namespace Landau.Fourier
set_option autoImplicit false
noncomputable section

theorem reflected_pair {m a D : ℤ → ℝ}
    (hm : ∀ n, m (-n) = m n) (hD : ∀ n, D (-n) = D n)
    (hp : ∀ n : ℤ, |D n| ≤ Real.sqrt (a (n-1) * m (n+1)))
    (n : ℤ) (hn : n ≠ 0) :
    |D n| ≤ Real.sqrt (a ↑(lowEdge n).natAbs * m (highEdge n)) := by
  by_cases h : 0 < n
  · have hl : (↑(lowEdge n).natAbs : ℤ) = n - 1 := by
      unfold lowEdge
      split_ifs <;> omega
    have hh : highEdge n = n + 1 := by
      unfold highEdge
      split_ifs <;> omega
    rw [hl,hh]
    exact hp n
  · have hl : (↑(lowEdge n).natAbs : ℤ) = -n - 1 := by
      unfold lowEdge
      split_ifs <;> omega
    have hh : highEdge n = -((-n) + 1) := by
      unfold highEdge
      split_ifs <;> omega
    rw [hl,hh,hm,← hD n]
    exact hp (-n)

end
end Landau.Fourier
