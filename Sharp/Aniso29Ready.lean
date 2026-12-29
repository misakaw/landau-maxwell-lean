module
public import Sharp.Aniso29Rotate
public import Sharp.Coupon28Rate
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {d : ℕ} {S : Set ℝ} {t : ℝ} {k : Fin d}

namespace Delta

theorem q_eq_of_ready {A : Scheme d} {T : ℝ} (h : Turn.Ready A k T)
    (ht : t ∈ Icc 0 T) (i j : Fin d)
    (hm : Turn.missing k i j ≠ 0) : A.q t i = A.q t j := by
  have hi : i ≠ k := by
    intro hik
    subst i
    simp [Turn.missing, star, off] at hm
  have hj : j ≠ k := by
    intro hjk
    subst j
    simp [Turn.missing, star, off] at hm
  have hlev := h.level t ht i j hi hj
  have hrow : row (star k) (A.p t) i = row (star k) (A.p t) j := by
    unfold row
    simp [star, off, hi, hj]
  have hdrift : drift (star k) i = drift (star k) j := by
    unfold drift
    simp [star, off, hi, hj]
  change force A.L (A.p t) (A.c t) i = force A.L (A.p t) (A.c t) j
  rw [h.mask]
  unfold force
  rw [hrow, hdrift, hlev]

theorem cold_trace_scaled_change_of_ready {A : Scheme d} {T a b : ℝ}
    {F : ℝ → Space d → ℝ} (hv : Turn.Ready A k T)
    (hu : t ∈ Icc 0 T)
    (hj : Jet (Icc a b) t F
      (fun x => -Velocity.backward (A.M t) (F t) x + quad (A.q t) x)) :
    Change (A.M t) (Icc a b) t (fun s x => A.u s*coldTrace k (F s) x)
      (fun x => A.c t*coldTrace k (F t) x +
        4*A.u t*(coldRot k (A.M t) (F t) x +
          heat (coldDist k (A.M t)) (F t) x)) := by
  exact cold_trace_scaled_change k (A.M t) (A.q t)
    ((hv.valid.clock t hu).hasDerivWithinAt)
    (fun i j hm => q_eq_of_ready hv hu i j hm) hj

end Delta
end Dual
end
end Landau.Sharp
