module
public import Sharp.ClockSpread
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


variable [NeZero d] {E : Experiment d} {V : World d → Space d}

def ClockDerivative (E : Experiment d) (μ : Measure (Space d)) (t : ℝ)
    (V : World d → Space d) : Prop :=
  (∀ i, MemLp (fun p => V p i) 2 (E.P.prod μ)) ∧
    ∀ i, Tendsto (fun h => ∫ p, (clockQuot E μ t h p i - V p i)^2 ∂E.P.prod μ)
      (𝓝[≠] (0:ℝ)) (𝓝 0)

theorem clock_derivative_exists (E : Experiment d) (hv : MomentFlow ν) (he : ν 0 = μ)
    (ht : 0 < t) : ∃ V, ClockDerivative E μ t V := by
  obtain ⟨V,hm,hl,_⟩ := clock_tangent E hv he ht
  exact ⟨V,hm.2.1,hl⟩

theorem ClockDerivative.tangent (h : ClockDerivative E μ t V)
    (hv : MomentFlow ν) (he : ν 0 = μ) (ht : 0 < t) :
    LawTangent (E.P.prod μ) ν t (clockPosition E μ t) V := by
  refine ⟨clock_law E hv he ht,h.1,clockQuot E μ t,?_,h.2⟩
  filter_upwards [clock_event ht zero_lt_one] with k hk
  rw [clock_travel E μ t hk.1]
  exact clock_law E hv he hk.2.1

def clockCentered (E : Experiment d) (μ : Measure (Space d)) (t : ℝ) (p : World d) :
    Space d := fun i => clockPosition E μ t p i - Real.exp (-2*t)*p.2 i

def clockCenteredV (V : World d → Space d) (t : ℝ) (p : World d) :
    Space d := fun i => V p i + 2*Real.exp (-2*t)*p.2 i

theorem clock_label_square (E : Experiment d) (hs : Standard μ) (i : Fin d) :
    Mean (E.P.prod μ) (diagonal μ i) (fun p => (p.2 i)^2) := by
  have := hs.prob
  exact (hs.mean_second i).preserving measurePreserving_snd

theorem clock_center_variance (E : Experiment d) (hv : MomentFlow ν) (he : ν 0 = μ)
    (ht : 0 < t) (i : Fin d) :
    Mean (E.P.prod μ) (clockVar μ t i) (fun p => (clockCentered E μ t p i)^2) := by
  have hs : Standard μ := he ▸ hv.normal 0 le_rfl
  have hx := ((hv.normal t ht.le).mean_second i).preserving (clock_law E hv he ht)
  have hz := clock_label_mean E hv he ht i
  have hy := clock_label_square E hs i
  have h := (hx.sub (hz.scale (2*Real.exp (-2*t)))).add (hy.scale (Real.exp (-2*t)^2))
  refine (Mean.change_value h ?_).congr ?_
  · rw [clockVar,clockTemp_eq hv he ht.le]
    ring
  · intro p
    unfold clockCentered
    ring

theorem ClockDerivative.label (h : ClockDerivative E μ t V)
    (hv : MomentFlow ν) (he : ν 0 = μ) (ht : 0 < t) (i : Fin d) :
    Mean (E.P.prod μ) (-2*Real.exp (-2*t)*diagonal μ i) (fun p => p.2 i*V p i) :=
  ⟨(clock_label_mem E (he ▸ hv.normal 0 le_rfl) i).integrable_mul (h.1 i),
    clock_speed_label E hv he ht i (h.1 i) (h.2 i)⟩

theorem ClockDerivative.center_covariance (h : ClockDerivative E μ t V)
    (hv : MomentFlow ν) (he : ν 0 = μ) (ht : 0 < t) (i : Fin d) :
    Mean (E.P.prod μ) (clockVarHalf μ t i)
      (fun p => clockCentered E μ t p i * clockCenteredV V t p i) := by
  have hs : Standard μ := he ▸ hv.normal 0 le_rfl
  have hx : Mean (E.P.prod μ) (varianceRate ν t i/2)
      (fun p => clockPosition E μ t p i * V p i) :=
    ⟨(clock_mem E hv he ht i).integrable_mul (h.1 i),
      tangent_covariance hv ht (h.tangent hv he ht) i⟩
  have hz := clock_label_mean E hv he ht i
  have hy := clock_label_square E hs i
  have hk := ((hx.add (hz.scale (2*Real.exp (-2*t)))).sub
    ((h.label hv he ht i).scale (Real.exp (-2*t)))).sub (hy.scale (2*Real.exp (-2*t)^2))
  refine (Mean.change_value hk ?_).congr ?_
  · rw [clockVarHalf,clockTemp_eq hv he ht.le,varianceRate]
    ring
  · intro p
    unfold clockCentered clockCenteredV
    ring

theorem ClockDerivative.center_residual (h : ClockDerivative E μ t V)
    (hv : MomentFlow ν) (he : ν 0 = μ) (hs : Standard μ) (ht : 0 < t)
    (i : Fin d) (A : ℝ) :
    Mean (E.P.prod μ) (clockResidual hv.dim hs t i A)
      (fun p => (clockCenteredV V t p i - A*clockCentered E μ t p i)^2) := by
  have ht' : Mean (E.P.prod μ) (clockCoordSpeed hv.dim hs i t) (fun p => (V p i)^2) :=
    ⟨(h.1 i).integrable_sq,clock_speed_coordinate E hv he hs ht h.1 h.2 i⟩
  have ha := (ht'.add ((h.label hv he ht i).scale (4*Real.exp (-2*t)))).add
    ((clock_label_square E hs i).scale (4*Real.exp (-2*t)^2))
  have hb := (ha.sub ((h.center_covariance hv he ht i).scale (2*A))).add
    ((clock_center_variance E hv he ht i).scale (A^2))
  refine (Mean.change_value hb ?_).congr ?_
  · unfold clockResidual
    ring
  · intro p
    unfold clockCenteredV
    ring

#print axioms ClockDerivative.center_covariance
#print axioms ClockDerivative.center_residual

end
end Landau.Sharp
