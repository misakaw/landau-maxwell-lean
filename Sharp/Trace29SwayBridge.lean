module
public import Sharp.Trace29InverseEntry
public import Sharp.Sway29Track

@[expose] public section
namespace Landau.Sharp.Trace29

open scoped Matrix MatrixOrder
open Filter Topology
open Landau.Velocity
open Landau.Sharp.Sway
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

/-- Scaling a physical covariance by `y⁻²` turns its short-time floor into
the dimension-uniform inverse precision required by Sway. -/
theorem scaled_path_inverse_entry_cap {d : ℕ}
    (Q C : Mat d) (y n : ℝ) (j : Fin d)
    (hy : 0 < y) (hn : 0 < n)
    (hscale : C = (y ^ 2)⁻¹ • Q)
    (hfloor : ((39 / 40 : ℝ) * n * y ^ 2) • (1 : Mat d) ≤ Q)
    (hC : C.PosDef) :
    C⁻¹ j j ≤ 40 / (39 * n) := by
  have hCfloor : ((39 / 40 : ℝ) * n) • (1 : Mat d) ≤ C := by
    have hs := smul_le_smul_of_nonneg_left hfloor (inv_nonneg.mpr (sq_nonneg y))
    rw [hscale]
    have hcoef : (y ^ 2)⁻¹ * ((39 / 40 : ℝ) * n * y ^ 2) = ((39 / 40 : ℝ) * n) := by
      field_simp
    simpa [smul_smul, hcoef] using hs
  have hentry := inverse_entry_le_of_floor C ((39 / 40 : ℝ) * n) j hC
    (by positivity) hCfloor
  have heq : 1 / ((39 / 40 : ℝ) * n) = 40 / (39 * n) := by
    field_simp
  rw [heq] at hentry
  exact hentry

namespace Sway.Track

/-- Assemble the analytic precision bound with the path regularity and moment
inputs used by `Sway.route`. -/
theorem boundedAt_of_scaled_path {m d : ℕ}
    (R : Track m d) (j : Fin d) (M : Space d) (L y n x : ℝ)
    (hSmooth : ∀ᶠ r in 𝓝 x, R.Smooth M r)
    (hC : ∀ i, (R.C x i).PosDef)
    (hscale : ∀ i, ∃ Q : Mat d,
      R.C x i = (y ^ 2)⁻¹ • Q ∧
      ((39 / 40 : ℝ) * n * y ^ 2) • (1 : Mat d) ≤ Q)
    (hn : 0 < n) (hy : 0 < y)
    (hsecond : ∑ i, R.w i * (R.H i)^2 ≤ L)
    (hfourth : ∑ i, R.w i * (R.H i)^4 ≤ 3 * L ^ 2) :
    R.BoundedAt j M (40 / (39 * n)) L x := by
  refine ⟨hSmooth, ?_, hsecond, hfourth⟩
  intro i
  obtain ⟨Q, hQi, hfloor⟩ := hscale i
  exact scaled_path_inverse_entry_cap Q (R.C x i) y n j hy hn hQi hfloor (hC i)

end Sway.Track

end Landau.Sharp.Trace29
end
