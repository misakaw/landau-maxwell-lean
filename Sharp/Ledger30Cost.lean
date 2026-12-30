module
public import Sharp.Ledger29Quote
public import Sharp.Sill29Cost
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Ledger
open Sill (Frame State restore)
open Recursion (mean velocity cov rate)
open SingleAxis (join)

/-- The covariance entries of a restored state are exactly the frame main block. -/
theorem restore_cov_eq_main {q : ℕ} (p : ℝ → Sill.Frame)
    (k : Fin (q+1)) (c : ℝ) (x : Sill.State q) :
    cov (restore p k c 1 x) = (p 1).main k 1 x := by
  ext i j
  simp [restore, Sill.Frame.piece, Recursion.pack, Recursion.cov, Sill.Frame.main]

/-- The rate entries of a restored state are exactly the frame tangent block. -/
theorem restore_rate_eq_tangent {q : ℕ} (p : ℝ → Sill.Frame)
    (k : Fin (q+1)) (c : ℝ) (x : Sill.State q) :
    rate (restore p k c 1 x) = (p 1).tangent k 1 x := by
  ext i j
  simp [restore, Sill.Frame.piece, Recursion.pack, Recursion.rate, Sill.Frame.tangent]

/-- The adjusted restored mean is the vector encoded by quote slots 11 and 12. -/
theorem restore_adjusted_mean_eq_join {q : ℕ} (p : ℝ → Sill.Frame)
    (k : Fin (q+1)) (c : ℝ) (x : Sill.State q) :
    Hinge.adjusted k (2/5) 0 (mean (restore p k c 1 x))
        (velocity (restore p k c 1 x)) =
      join k (c * ((p 1).s * x.H - (2/5:ℝ) * x.F))
        (fun i => c * (p 1).s * x.J i) := by
  have hm : mean (restore p k c 1 x) =
      join k (c*x.F) (fun i => c*x.G i) := by
    funext i
    rcases Fin.eq_self_or_eq_succAbove k i with hi | ⟨j, rfl⟩
    · subst i
      simp [restore, Sill.Frame.piece, Recursion.pack, Recursion.mean,
        SingleAxis.join_hot]
    · simp [restore, Sill.Frame.piece, Recursion.pack, Recursion.mean,
        SingleAxis.join_cold]
  have hv : velocity (restore p k c 1 x) =
      join k (c*(p 1).s*x.H) (fun i => c*(p 1).s*x.J i) := by
    funext i
    rcases Fin.eq_self_or_eq_succAbove k i with hi | ⟨j, rfl⟩
    · subst i
      simp [restore, Sill.Frame.piece, Recursion.pack, Recursion.velocity,
        SingleAxis.join_hot]
    · simp [restore, Sill.Frame.piece, Recursion.pack, Recursion.velocity,
        SingleAxis.join_cold]
  rw [hm, hv]
  rw [Aperture.adjusted_join (k:=k) (2/5) 0
    (fun i => c*x.G i) (fun i => c*(p 1).s*x.J i)
    (c*x.F) (c*(p 1).s*x.H)]
  simp only [zero_mul, sub_zero]
  congr 1
  ring

#print axioms restore_cov_eq_main
#print axioms restore_rate_eq_tangent
#print axioms restore_adjusted_mean_eq_join

end Ledger
end
end Landau.Sharp
