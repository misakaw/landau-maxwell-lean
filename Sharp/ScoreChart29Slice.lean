module
public import Sharp.TangentSpectral28
public import Sharp.ShadowLaw29Affine
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace ScoreChart
variable {d : ℕ}

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open ShadowLaw (unscale coldScale hotScale coldScale_pos hotScale_pos input)
open Tangent (side)
open scoped Matrix BigOperators NNReal
variable {q : ℕ} {k i : Fin (q+1)} {x v y : Space (q+1)}
  {z w : Space q} {a b c l s t : ℝ}
open ProbabilityTheory
variable {m : ℝ≥0} {σ : ℝ → ℝ → Measure ℝ}
    {F : Space q × ℝ → ℝ} {G : Space q → ℝ}

def gaussian (q : ℕ) := Measure.pi (fun _ : Fin q => gaussianReal 0 2)

def joint (p : ℝ → ℝ → ℝ → ℝ) (z : Space q) : Measure (Space q × ℝ) :=
  volume.withDensity (fun u => ENNReal.ofReal (jointDensity p z u))

theorem positive_density {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p : X → ℝ} (hp : Measurable p) (hn : ∀ x, 0 < p x) (f : X → ℝ) :
    (Integrable f (μ.withDensity (fun x => ENNReal.ofReal (p x))) ↔
      Integrable (fun x => p x*f x) μ) ∧
    (∫ x, f x ∂(μ.withDensity (fun x => ENNReal.ofReal (p x)))) =
      (∫ x, p x*f x ∂μ) := by
  rw [integrable_withDensity_iff_integrable_smul' hp.ennreal_ofReal
    (ae_of_all μ fun _ => ENNReal.ofReal_lt_top),integral_withDensity_eq_integral_toReal_smul
    hp.ennreal_ofReal (ae_of_all μ fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (hn _).le]

theorem gaussian_eq (g : Space q → ℝ) :
    (Integrable g (gaussian q) ↔ Integrable (fun w => gauss 2 w*g w)) ∧
    (∫ w, g w ∂gaussian q) = ∫ w, gauss 2 w*g w := by
  rw [gaussian,endpoint_density]
  exact positive_density volume (smooth_gauss 2).continuous.measurable
    (fun w => gauss_pos w (by norm_num)) g

variable {p : ℝ → ℝ → ℝ → ℝ} {L K : ℝ}

def slice (p : ℝ → ℝ → ℝ → ℝ) (z : Space q) (F : Space q × ℝ → ℝ) (w : Space q) :=
  ∫ t, fiberDensity p z w t*F (w,t)

theorem vertical (hp : BridgeDensities p L K) (hi : Integrable F (joint p z)) :
    Integrable (slice p z F) (gaussian q) ∧
      (∫ y, F y ∂joint p z) = ∫ w, slice p z F w ∂gaussian q := by
  obtain ⟨hh,he⟩ := positive_density volume (jointDensity_meas hp z) (jointDensity_pos hp z) F
  have hf : Integrable (fun y => jointDensity p z y*F y) (volume.prod volume) := hh.mp hi
  have hu (w : Space q) :
      (∫ t, jointDensity p z (w,t)*F (w,t)) = gauss 2 w * slice p z F w := by
    simp only [jointDensity,mul_assoc,integral_const_mul,slice]
  rw [joint,he,Measure.volume_eq_prod,integral_prod _ hf,(gaussian_eq _).2]
  constructor
  · exact (gaussian_eq _).1.mpr (hf.integral_prod_left.congr (ae_of_all _ hu))
  exact integral_congr_ae (ae_of_all _ hu)

#print axioms vertical

end ScoreChart
end
end Landau.Sharp
