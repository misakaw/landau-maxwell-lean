module
public import Sharp.ScoreChart29Frame
public import Sharp.ScoreChart29Support
public import Sharp.Beryl29Variance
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
open Hinge (Fixed)
open FrameLaw (matrix fixed)
open Flex (Mat)
variable {A D : Mat (q+1)}
variable {J : Space q ≃L[ℝ] Space q} {S : ℝ} {m : ℝ≥0}
  {Ω : Type*} [MeasurableSpace Ω] (E : PinForm.Ensemble Ω q)
open Tangent (offset first last)
variable {σ : ℝ → ℝ → Measure ℝ} {g : Space q → ℝ} {u h : Space q} {R : ℝ}
open Tangent (normalize floorVar)
open ShadowLaw (observation)
variable {μ : Measure (FrameLaw.Frame k)} {ν : Measure (Space (q+1))}
open FrameLaw (law rotated)
open ScalarRisk (direction)
open Vista (Strip hotAt coldAt spreadAt rho deviation)
open ShadowLaw (initial finer)
open Dual.SplitHeat.BeamModel (beta)
variable {T δ r P Q : ℝ}
theorem charge_upper (hu : Strip (q+1) T δ r) (k : Fin (q+1)) (x : Space (q+1))
    (hP : P ≤ spreadAt δ T k x * r2 (coldAt δ T k x) * (1-(rho (beta (q+1)) T)^2) +
      (rho (beta (q+1)) T)^2 * r2 (coldAt δ T k x)^2 * deviation (beta (q+1)) T)
    (hP' : P ≤ spreadAt δ T k x ^ 2/(2*beta (q+1)))
    (hQ : Q ≤ r2 (coldAt δ T k x) * (1-(rho (beta (q+1)) T)^2)) :
    charge q (spreadAt δ T k x) P Q ≤ Beryl.variance T k x := by
  let W := (beta (q+1)/spreadAt δ T k x)^2*(P/9+4*spreadAt δ T k x/45*Q)
  have hW : Beryl.Predict δ T k x W := ⟨P,Q,hQ,hP,hP',le_rfl⟩
  exact hW.loss hu (by unfold charge W; rw [mul_assoc])

/-- Scalar estimates to be supplied for each rotational law. -/
def Estimates (S T : ℝ) (μ : Measure (FrameLaw.Frame k)) (x : Space (q+1)) :=
  let j := beta (q+1)
  let R := r2 x
  let h := rho j T • side k x
  ∃ g : Space q → ℝ, Measurable g ∧
    (∀ O : FrameLaw.Frame k, Integrable (squared S (direction O x) g) (gaussian q)) ∧
    Integrable (fun O => ∫ w, squared S (direction O x) g w ∂gaussian q) μ ∧
    Integrable (fun O => r2 (direction O x-h)) μ ∧
    (∫ O, ∫ w, squared S (direction O x) g w ∂gaussian q ∂μ) ≤
      S*R*(1-(rho j T)^2)+(rho j T)^2*R^2*deviation j T ∧
    (∫ O, ∫ w, squared S (direction O x) g w ∂gaussian q ∂μ) ≤ S^2/(2*j) ∧
    (∫ O, r2 (direction O x-h) ∂μ) ≤ R*(1-(rho j T)^2)

theorem prediction (he : PinForm.Centered E)
    (hu : Strip (q+1) T δ r) (hm : Chime.Moments (finer k x T δ))
    (h : ∀ μ : Measure (FrameLaw.Frame k), IsProbabilityMeasure μ → FrameLaw.Axes T μ →
      Estimates (spreadAt δ T k x) T μ (coldAt δ T k x)) :
    FrameLaw.Prediction T k x (finer k x T δ) (fine E k x T δ) := by
  have hd := hu.dim
  have hq : 0 < q := by omega
  have hl := (Hinge.relative_mem hu.time (Ioc_subset_Icc_self hu.range)).1
  have hc : 0 ≤ 2*(δ/scale T) := by positivity
  have hw := units hq hc k (hotAt δ T k x) (coldAt δ T k x)
  intro μ hμ ho
  obtain ⟨g,hg,hs,hi,hj,hP,hP',hQ⟩ := h μ hμ ho
  obtain ⟨hp,hb⟩ := frame_bound E he hc hw (ShadowLaw.cold_zero δ T k x) hm hg hs hi hj
  exact ⟨_,hp,hb.trans (charge_upper hu k x hP hP' hQ)⟩

#print axioms charge_upper
#print axioms prediction

end ScoreChart
end
end Landau.Sharp
