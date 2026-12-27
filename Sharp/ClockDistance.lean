module
public import Sharp.ClockNorm
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → Space d}

theorem clockDot_int (hx : ∀ i, MemLp (fun w => X w i) 2 P)
    (hy : ∀ i, MemLp (fun w => Y w i) 2 P) :
    Integrable (fun w => clockDot (X w) (Y w)) P :=
  integrable_finsetSum _ fun i _ => (hx i).integrable_mul (hy i)

theorem clockDot_integral (hx : ∀ i, MemLp (fun w => X w i) 2 P)
    (hy : ∀ i, MemLp (fun w => Y w i) 2 P) :
    (∫ w, clockDot (X w) (Y w) ∂P) = ∑ i, ∫ w, X w i * Y w i ∂P :=
  integral_finsetSum _ fun i _ => (hx i).integrable_mul (hy i)

variable [NeZero d]

theorem clock_mem (E : Experiment d) (hv : MomentFlow ν) (he : ν 0 = μ)
    (ha : 0 < a) (i : Fin d) :
    MemLp (fun p => clockPosition E μ a p i) 2 (E.P.prod μ) :=
  ((hv.normal a ha.le).velocity i).comp_measurePreserving (clock_law E hv he ha)

theorem clock_cross_moment (E : Experiment d) (hv : MomentFlow ν) (he : ν 0 = μ)
    (ha : 0 < a) (hb : 0 < b) :
    (∫ p, clockDot (clockPosition E μ a p) (clockPosition E μ b p) ∂E.P.prod μ) =
        (d:ℝ)-clockDeficit μ a b := by
  let X := clockPosition E μ a
  let Y := clockPosition E μ b
  have hx : Mean (E.P.prod μ) (d:ℝ) (fun p => r2 (X p)) :=
    (hv.normal a ha.le).total.preserving (clock_law E hv he ha)
  have hy : Mean (E.P.prod μ) (d:ℝ) (fun p => r2 (Y p)) :=
    (hv.normal b hb.le).total.preserving (clock_law E hv he hb)
  let J := ∫ p, clockDot (X p) (Y p) ∂E.P.prod μ
  have hj : Mean (E.P.prod μ) J (fun p => clockDot (X p) (Y p)) :=
    ⟨clockDot_int (clock_mem E hv he ha) (clock_mem E hv he hb),rfl⟩
  have haux (c : ℝ) : d+c^2*(d:ℝ)+2*c*J ≤
      d+c^2*(d:ℝ)+2*c*((d:ℝ)-clockDeficit μ a b) := by
    have h := clock_square_bound E hv he ha hb c
    simp_rw [clock_quadratic,clockDot_self] at h
    rw [← ((hx.add (hy.scale (c^2))).add (hj.scale (2*c))).value]
    exact h
  change J = _
  linarith only [haux 1,haux (-1)]

/-- Exact squared displacement, on the true solution and with no
extra assumptions on the initial diffusivities. -/
theorem clock_distance (E : Experiment d) (hv : MomentFlow ν) (he : ν 0 = μ)
    (ha : 0 < a) (hb : 0 < b) :
    Mean (E.P.prod μ) (2*clockDeficit μ a b)
      (fun p => r2 (clockPosition E μ a p - clockPosition E μ b p)) := by
  have hx := (hv.normal a ha.le).total.preserving (clock_law E hv he ha)
  have hy := (hv.normal b hb.le).total.preserving (clock_law E hv he hb)
  have hj : Mean (E.P.prod μ) ((d:ℝ)-clockDeficit μ a b)
      (fun p => clockDot (clockPosition E μ a p) (clockPosition E μ b p)) :=
    ⟨clockDot_int (clock_mem E hv he ha) (clock_mem E hv he hb),clock_cross_moment E hv he ha hb⟩
  exact (((hx.add hy).sub (hj.scale 2)).change_value (by ring : (d:ℝ)+d-2*(d-clockDeficit μ a b)
    = 2*clockDeficit μ a b)).congr (fun p => (clockDot_diff _ _).symm)

#print axioms clock_cross_moment
#print axioms clock_distance

end
end Landau.Sharp
