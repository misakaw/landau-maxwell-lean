module
public import Sharp.ScoreChart29Factors
public import Sharp.ScoreChart29Slice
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

open Landau.Sharp.Dual Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open ShadowLaw (unscale coldScale hotScale coldScale_pos hotScale_pos input)
open Tangent (side)
open scoped Matrix BigOperators NNReal
variable {q : ℕ} {k i : Fin (q+1)} {x v y : Space (q+1)}
  {z w : Space q} {a b c l s t : ℝ}
open Dual.SplitHeat.BeamModel (beta)
variable {S j D B : ℝ}
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {π : Measure X} {ν : Measure Y} {f g : X → ℝ} {H : X × Y → ℝ}

instance gaussian_probability (q : ℕ) : IsProbabilityMeasure (gaussian q) := by
  unfold gaussian
  infer_instance

theorem charge_integral (q : ℕ) (S : ℝ) (hf : Integrable f π) (hg : Integrable g π) :
    Integrable (fun x => charge q S (f x) (g x)) π ∧
      (∫ x, charge q S (f x) (g x) ∂π) =
        charge q S (∫ x, f x ∂π) (∫ x, g x ∂π) := by
  have hh := (hf.div_const 9).add (hg.const_mul (4*S/45))
  unfold charge
  refine ⟨hh.const_mul _,?_⟩
  rw [integral_const_mul,integral_add (hf.div_const 9) (hg.const_mul (4*S/45)),
    integral_div,integral_const_mul]

theorem charge_const [IsProbabilityMeasure π] (q : ℕ) (S : ℝ)
    (hf : Integrable f π) (B : ℝ) :
    Integrable (fun x => charge q S (f x) B) π ∧
      (∫ x, charge q S (f x) B ∂π) = charge q S (∫ x, f x ∂π) B := by
  simpa using charge_integral q S hf (integrable_const (μ:=π) B)

theorem charge_mono {A C : ℝ} (q : ℕ) (S : ℝ) (ha : A ≤ C) (B : ℝ) :
    charge q S A B ≤ charge q S C B := by
  unfold charge
  gcongr

theorem budget [SFinite π] [SFinite ν] (q : ℕ) (S : ℝ)
    (hf : Integrable f π) (hg : Integrable g π) (hi : Integrable H (π.prod ν))
    (h : ∀ x, Integrable (fun y => H (x,y)) ν →
      (∫ y, H (x,y) ∂ν) ≤ charge q S (f x) (g x)) :
    (∫ u, H u ∂π.prod ν) ≤ charge q S (∫ x, f x ∂π) (∫ x, g x ∂π) := by
  obtain ⟨hh,he⟩ := charge_integral q S hf hg
  rw [integral_prod H hi,← he]
  exact integral_mono_ae hi.integral_prod_left hh
    (hi.prod_right_ae.mono fun x hx => h x hx)

#print axioms charge_const
#print axioms budget

end ScoreChart
end
end Landau.Sharp
