module
public import Sharp.Chime29Moment
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Lyre
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Velocity.Atom Landau.Angular
open Chime (Moments Converges)
open scoped RealInnerProductSpace
variable {μ ν : Measure (Space d)} {f g p q w : Space d → ℝ} {n : ℕ} {a s : ℝ}

def Light (μ : Measure (Space d)) :=
  ∃ a : ℝ, 0 < a ∧ Integrable (fun x => Real.exp (a*‖x‖)) μ

def Determinate (d : ℕ) : Prop :=
  ∀ (μ ν : Measure (Space d)), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    Moments μ → Moments ν → Light μ → Light ν →
    (∀ ⦃n f⦄, Poly (d:=d) n f → (∫ x, f x ∂μ) = ∫ x, f x ∂ν) → μ = ν

theorem poly_lp (h : Moments μ) (hf : Poly n f) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq hf.smooth.continuous.aestronglyMeasurable).mpr
    (h (hf.pow 2))

theorem half_exp (ht : Light μ) :
    ∃ a : ℝ, 0 < a ∧ MemLp (fun x => Real.exp (a*‖x‖)) 2 μ := by
  obtain ⟨a,ha,h⟩ := ht
  refine ⟨a/2,by positivity,(memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_⟩
  simpa only [sq,← Real.exp_add,← add_mul,add_halves] using
    (show Integrable (fun x => Real.exp (a*‖x‖)) μ from h)

def tilt (μ : Measure (Space d)) (w : Space d → ℝ) (s : ℝ) :=
  μ.withDensity (fun x => ENNReal.ofReal (s*w x))

structure UnitWeight (μ : Measure (Space d)) (w : Space d → ℝ) (s : ℝ) : Prop where
  meas : Measurable w
  nonneg : ∀ x, 0 ≤ w x
  sq : MemLp w 2 μ
  scale : 0 ≤ s
  norm : s*(∫ x, w x ∂μ) = 1

theorem UnitWeight.integrable (h : UnitWeight μ w s) (hf : MemLp f 2 μ) :
    Integrable f (tilt μ w s) := by
  have hn (x) := mul_nonneg h.scale (h.nonneg x)
  unfold tilt
  apply (integrable_withDensity_iff_integrable_smul'
    (show Measurable (fun x => s*w x) from measurable_const.mul h.meas).ennreal_ofReal (ae_of_all μ fun _ => ENNReal.ofReal_lt_top)).mpr
  simpa only [ENNReal.toReal_ofReal (hn _),smul_eq_mul,Pi.mul_apply,mul_assoc] using
    (h.sq.integrable_mul hf).const_mul s

theorem UnitWeight.value (h : UnitWeight μ w s) (f : Space d → ℝ) :
    (∫ x, f x ∂(tilt μ w s)) = s*∫ x, w x*f x ∂μ := by
  have hn (x) := mul_nonneg h.scale (h.nonneg x)
  unfold tilt
  rw [integral_withDensity_eq_integral_toReal_smul
    (show Measurable (fun x => s*w x) from measurable_const.mul h.meas).ennreal_ofReal (ae_of_all μ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul,mul_assoc,integral_const_mul]

theorem UnitWeight.prob [IsProbabilityMeasure μ] (h : UnitWeight μ w s) :
    IsProbabilityMeasure (tilt μ w s) := by
  constructor
  unfold tilt
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((h.sq.integrable (by norm_num)).const_mul s)
      (ae_of_all _ fun x => mul_nonneg h.scale (h.nonneg x)),
    integral_const_mul,h.norm,ENNReal.ofReal_one]

theorem UnitWeight.moments (h : UnitWeight μ w s) (hm : Moments μ) :
    Moments (tilt μ w s) := by
  intro _ _ hf
  exact h.integrable (poly_lp hm hf)

theorem UnitWeight.light (h : UnitWeight μ w s) (ht : Light μ) :
    Light (tilt μ w s) := by
  obtain ⟨a,ha,he⟩ := half_exp ht
  exact ⟨a,ha,h.integrable he⟩

#print axioms UnitWeight.light
#print axioms UnitWeight.value

end Lyre
end
end Landau.Sharp
