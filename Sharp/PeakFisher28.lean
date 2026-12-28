module
public import Sharp.PeakTangent28
public import Sharp.PeakHeat28
public import Sharp.PeakRate28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Peak

open Landau.Velocity.Atom Landau.Dynamics

variable {m : ℕ} {A : Cloud (Fin m) d}


variable [NeZero d] {x : Point m d} {u v : Space d → ℝ}

/-- The law has a smooth log density with the square integrability needed
for the Fisher functional. It is unique everywhere, including on null sets. -/
def Slice (x : Point m d) (t : ℝ) (u : Space d → ℝ) : Prop :=
  Prepared u ∧ lawAt x t = law u

theorem heat (hd : 2 ≤ d) (hx : Valid x) :
    ∃ R, Work.Heat (tagResidual (reference x) 0) R (lawAt x) (bandClock d 0) ∧
      R 0 = origin x := by
  obtain ⟨R,hR,h0,hh⟩ := residual_heat_candidate hd hx
  exact ⟨R,⟨hR,(bandClock_contDiff d 0).continuous,
    fun _ ht => bandClock_pos_of_pos hd le_rfl (by norm_num) ht,
    fun t ht => (linear hd hx).prob t ht.le,fun t ht => (hh t ht).1⟩,h0⟩

theorem slice_exists (hd : 2 ≤ d) (hx : Valid x) (ht : 0 < t) :
    ∃ u, Slice x t u ∧ ∀ i, info u i ≤ (bandClock d 0 t)⁻¹ := by
  obtain ⟨R,_,_,hh⟩ := residual_heat_candidate hd hx
  obtain ⟨he,hp,_,hi⟩ := hh t ht
  exact ⟨_,⟨hp,he⟩,hi⟩

theorem Slice.unique (hd : 2 ≤ d) (hx : Valid x) (ht : 0 < t) (hu : Slice x t u)
    (hv : Slice x t v) : u = v := by
  have hP := (linear hd hx).prob t ht.le
  have hp : IsProbabilityMeasure (law u) := hu.2 ▸ hP
  have hq : IsProbabilityMeasure (law v) := hv.2 ▸ hP
  have ha := ((Moving.density hu.1).canonical_ae hu.2).symm.trans
    ((Moving.density hv.1).canonical_ae hv.2)
  have h : u =ᵐ[volume] v := by
    filter_upwards [ha] with z hz
    exact Real.exp_injective hz
  exact Measure.eq_of_ae_eq h hu.1.smooth.continuous hv.1.smooth.continuous

/-- At positive times the two-sided derivative exists and equals minus
the full Fisher production for the prescribed temperature. -/
theorem derivative (hd : 2 ≤ d) (hx : Valid x) (ht : 0 < t) (hu : Slice x t u) :
    HasDerivAt (entropyAt (lawAt x))
      (-production u (prescribed (reference x) t) (order d)) t := by
  obtain ⟨R,h,_⟩ := heat hd hx
  rw [hu.unique hd hx ht (show Slice x t (Work.field R (bandClock d 0) t) from
    ⟨h.prepared ht,h.out t ht⟩)]
  exact from_heat hd hx ht h

theorem value_eq (hd : 2 ≤ d) (hx : Valid x) (ht : 0 < t) (hu : Slice x t u) :
    value x t = (Real.exp (2*t)-1) * (fisher u (prescribed (reference x) t) (order d) - d) := by
  rw [value,(derivative hd hx ht hu).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio t),
    production,neg_mul_neg]

#print axioms derivative
#print axioms value_eq

end Peak

end
end Landau.Sharp
