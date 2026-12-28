module
public import Sharp.TiltMixed28Components
public import Sharp.TiltMixed28Above
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace TiltMixed

open Landau.Dynamics Landau.Velocity.Atom

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}

open AngleMix

variable {n : ℕ} {w : Fin n → ℝ} {R : ℝ → Fin n → Point2 → ℝ}
    {V W : ℝ → Fin n → Fin 2 → ℝ}
    {S : ℝ → Fin n → Point2 → Fin 2 → ℝ}
    {T : ℝ → Fin n → Point2 → ℝ} {x : Point2} {q : Fin n → ℝ}

/-- An estimate on each finite mixture with all three score terms
included. Only the upper bound on the right uses polynomial moments. -/
theorem integrated {m : Measure Point2} (h : ∀ᵐ x ∂m, Positive w (R s) x)
    (hs : 0 ≤ s) (hq : ∀ i, V s i 1 = s*q i) (l z : ℝ) (c : Point2 → ℝ)
    (ha : Integrable (firstTerm w R W S s) m)
    (hb : Integrable (secondTerm w R V S T s) m)
    (hc : Integrable (thirdTerm w R V S T s) m)
    (hd : Integrable (totalCost w R V W S T s l z q c) m) :
    2*l*z*mixedScoreValue m w R V W S T s ≤
      ∫ x, totalCost w R V W S T s l z q c x ∂m := by
  change 2*l*z*((∫ x, firstTerm w R W S s x ∂m)+(∫ x, secondTerm w R V S T s x ∂m)+
    (∫ x, thirdTerm w R V S T s x ∂m)) ≤ _
  have hab : Integrable (fun x => firstTerm w R W S s x + secondTerm w R V S T s x) m := ha.add hb
  rw [← integral_add ha hb,← integral_add hab hc,← integral_const_mul]
  apply integral_mono_ae (((ha.add hb).add hc).const_mul _) hd
  filter_upwards [h] with x hx
  exact component_estimate hx W S T hs hq _ _ _

def meanCost (s y u v P Q C H K : ℝ) :=
  y*((11/8*u+v) + (8/11*P+Q) + (13/16+4/3*s)*C + (8/13*H+3/16*s*K))

theorem cap {y : ℝ} (hs : 0 ≤ s) (hy : 0 ≤ y) :
    meanCost s y (28/100) (501/1000) (52/100) (51/100) (152/100) 2 (4*(5/3)^2) ≤
      2*y*rate s := by
  unfold meanCost rate
  linarith only [hy,mul_nonneg hs hy]

theorem scaled_limit {D Z : ℕ → ℝ} {y : ℝ} (hy : 0 < y)
    (he : ∀ᶠ k in atTop, 2*Real.sqrt y*D k ≤ Z k)
    (hz : Above Z (2*y*rate s)) : Above D (rate s*Real.sqrt y) := by
  have hp : 0 < 2*Real.sqrt y := by positivity
  obtain ⟨f,hf,hf'⟩ := hz.majorant
  apply (above_of_tendsto (hf'.div_const (2*Real.sqrt y))).mono
  · filter_upwards [he] with i hi
    exact (le_div_iff₀ hp).mpr (by rw [mul_comm];exact hi.trans (hf i))
  rw [div_le_iff₀ hp]
  linarith only [congrArg (fun q => rate s*q) (Real.sq_sqrt hy.le)]

#print axioms integrated
#print axioms scaled_limit

end TiltMixed

end
end Landau.Sharp
