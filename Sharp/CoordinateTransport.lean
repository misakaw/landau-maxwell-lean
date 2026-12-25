module
public import Sharp.CoordinateSource
public import Landau.FlowDecay
@[expose] public section
namespace Landau.Velocity
open MeasureTheory Set Filter Topology Angular
open scoped ContDiff Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {d : ℕ} {ν : Curve d} {r s a b : ℝ}
  {U : Path d} {M : ℝ → Fin d → ℝ} (i : Fin d)


def axisEnergy (U : Path d) (i : Fin d) (z : Phase d) :=
  coordinateEnergy (U z.1) i z.2
def axisTime (M : ℝ → Fin d → ℝ) (U : Path d) (i : Fin d) (z : Phase d) :=
  coordinateRate (U z.1) (logRate (fieldWeights M z.1) (U z.1)) i z.2
def axisSource (M : ℝ → Fin d → ℝ) (U : Path d) (i : Fin d) (z : Phase d) :=
  -Real.exp (U z.1 z.2) *
    coordinateLocalSource (fieldWeights M z.1) (U z.1)
      (logRate (fieldWeights M z.1) (U z.1)) i z.2
def axisIntegral (M : ℝ → Fin d → ℝ) (U : Path d) (i : Fin d) (t : ℝ) :=
  ∫ x, axisSource M U i (t,x)

theorem Prepared.axis_energy {u : Space d → ℝ} (h : Prepared u) :
    Mean volume (info u i) (coordinateEnergy u i) :=
  (mean_energy (h.score i)).to_volume h.smooth.continuous

theorem SmoothedFlow.axis_transport (h : SmoothedFlow M U a b)
    (he : ContinuousOn (axisEnergy U i) (window a b))
    (hr : ContinuousOn (axisTime M U i) (window a b))
    (hs : ContinuousOn (axisSource M U i) (window a b))
    (h₁ : Integrable (axisEnergy U i) (slab a b))
    (h₂ : Integrable (axisSource M U i) (slab a b)) :
    Transport M (order d) (axisEnergy U i) (axisTime M U i)
      (axisSource M U i) (fun _ => 0) a b := by
  refine ⟨h.coefficients,he,hr,hs,continuousOn_const,?_,?_,?_,fun _ => le_rfl,
    fun _ ht => ((h.prepared _ ht).axis_energy i).integrable,h₁,h₂⟩
  · intro t ht
    have hu := (h.prepared t ht).smooth
    exact hu.exp.mul ((smooth_D i hu).pow 2)
  · exact fun x _ ht => h.coordinate_energy_derivative i x ht
  intro t ht x
  unfold axisTime axisSource axisEnergy
  rw [coordinate_local_balance _ _ (h.prepared t ht).smooth x,neg_mul,sub_zero,sub_eq_add_neg]
  rfl

theorem SmoothedFlow.axis_balance (h : SmoothedFlow M U a b)
    (hw : Transport M (order d) (axisEnergy U i) (axisTime M U i)
      (axisSource M U i) (fun _ => 0) a b) {t : ℝ} (ht : t ∈ Icc a b) :
    info (U t) i - info (U a) i = ∫ τ in a..t, axisIntegral M U i τ := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr (ht.1.trans ht.2)
  have hf := (hw.restrict_right ht.2).balance_time ht.1
  simp only [axisEnergy,sub_zero,((h.prepared t ht).axis_energy i).value,
    ((h.prepared a ha).axis_energy i).value] at hf
  rw [intervalIntegral.integral_of_le ht.1,← integral_Icc_eq_integral_Ioc]
  exact hf

#print axioms SmoothedFlow.axis_transport
#print axioms SmoothedFlow.axis_balance

end
end Landau.Velocity
