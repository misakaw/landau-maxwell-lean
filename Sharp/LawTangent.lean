module
public import Sharp.TravelIdentity
public import Sharp.ObservationLaw
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open Landau.Dynamics
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {d : ℕ} {ν : Curve d} {r s a b t : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y Z : Ω → Space d}

/-- A mean-square tangent of the laws at t. Neither pathwise
differentiability nor a dominating random variable is required. -/
def LawTangent (P : Measure Ω) (ν : Curve d) (t : ℝ) (Y V : Ω → Space d) : Prop :=
  MeasurePreserving Y P (ν t) ∧ (∀ i, MemLp (fun ω => V ω i) 2 P) ∧
    ∃ W : ℝ → Ω → Space d,
      (∀ᶠ h in 𝓝[≠] (0:ℝ), MeasurePreserving (travel Y (W h) h) P (ν (t+h))) ∧
      (∀ i, Tendsto (fun h => ∫ ω, (W h ω i - V ω i)^2 ∂P) (𝓝[≠] (0:ℝ)) (𝓝 0))

def liftedVelocity (V : Ω → Space d) (r : ℝ) (z : Ω × Space d) : Space d :=
  r • V z.1

variable {V : Ω → Space d}

/-- The same Gaussian is used at every time in the coupling. -/
theorem tangent_regularization (hv : MomentFlow ν) (hrs : Rescaling r s) (ht : 0 < t)
    (hm : LawTangent P ν t Y V) :
    along (flowCoeff ν r s) (flowLog ν r s) t =
      -workPair (P.prod (normalNoise d s)) (logMix (ν t) r s)
          (observe Y r) (liftedVelocity V r) := by
  obtain ⟨hy,hV,W,hz,herr⟩ := hm
  have := (hv.normal t ht.le).prob
  have := normalNoise_prob d hrs.2.1
  have ho := observe_law hy r hrs.2.1
  refine travel_identity (W := fun h => liftedVelocity (W h) r)
    hv hrs ht ho ?_ ?_ ?_
  · have hu : ∀ᶠ h in 𝓝[≠] (0:ℝ), -t < h :=
      (lt_mem_nhds (neg_neg_of_pos ht)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hz,hu] with h hh hp
    have := (hv.normal (t+h) (by linarith)).prob
    have he : travel (observe Y r) (liftedVelocity (W h) r) h =
        observe (travel Y (W h) h) r := by
      funext z i
      simp only [observe,travel,liftedVelocity,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [he]
    exact observe_law hh r hrs.2.1
  · intro i
    have hf : MeasurePreserving Prod.fst (P.prod (normalNoise d s)) P :=
      measurePreserving_fst
    exact ((hV i).comp_measurePreserving hf).const_mul r
  intro i
  have hh := (herr i).const_mul (r^2)
  rw [mul_zero] at hh
  refine hh.congr fun h => ?_
  have he (z : Ω × Space d) :
      (liftedVelocity (W h) r z i - liftedVelocity V r z i)^2 =
        r^2 * (W h z.1 i - V z.1 i)^2 := by
    simp only [liftedVelocity,Pi.smul_apply,smul_eq_mul,← mul_sub,mul_pow]
  simp_rw [he]
  rw [integral_const_mul,integral_fun_fst (fun ω => (W h ω i-V ω i)^2),probReal_univ,one_smul]

end
end Landau.Sharp
