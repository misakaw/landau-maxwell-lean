module
public import Sharp.Veil29MeasureScore
@[expose] public section
namespace Landau.Sharp
open Filter
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Veil29

/-- The quotient and square-root calculus for a mixture density path. The
remaining analytic task is to justify the two component integrals' derivatives
under the label measure. -/
theorem joint_root_score_hasDerivAt
    (D N : ℝ → ℝ) (reference q dD dN : ℝ)
    (hD : HasDerivAt D dD q) (hN : HasDerivAt N dN q)
    (hpos : 0 < D q) :
    HasDerivAt (fun u => Real.sqrt (D u) * (N u / D u - reference))
      ((dD / (2 * Real.sqrt (D q))) * ((fun u => N u / D u - reference) q) +
        Real.sqrt (D q) *
          (((dN * D q - N q * dD) / D q ^ 2) - 0)) q := by
  have hroot := hD.sqrt hpos.ne'
  have hquot := hN.div hD hpos.ne'
  have hquot' : HasDerivAt (fun u => N u / D u)
      ((dN * D q - N q * dD) / D q ^ 2) q := by
    exact hquot
  have hsub := hquot'.sub (hasDerivAt_const q reference)
  have hprod := hroot.mul hsub
  exact hprod

#print axioms joint_root_score_hasDerivAt

end Veil29
end
end Landau.Sharp
