module
public import Sharp.PositiveInformation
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

omit [IsProbabilityMeasure P] in
theorem projected_work {U Y V : Ω → ℝ} {T I : ℝ}
    (hT : 0 < T) (hU : MemLp U 2 P) (hY : MemLp Y 2 P) (hV : MemLp V 2 P)
    (h₁ : (∫ ω, U ω * Y ω ∂P) = 1)
    (h₂ : (∫ ω, Y ω ^ 2 ∂P) = T) (hI : (∫ ω, U ω ^ 2 ∂P) ≤ I) (A : ℝ) :
    (∫ ω, U ω*V ω ∂P) ≤ (∫ ω, Y ω*V ω ∂P)/T +
      Real.sqrt (I - 1/T) * Real.sqrt (∫ ω, (V ω-A*Y ω)^2 ∂P) := by
  let R (ω : Ω) := -U ω + Y ω / T
  let S (ω : Ω) := V ω - A*Y ω
  have hp : MemLp (fun ω => -U ω) 2 P := hU.neg
  have hr : MemLp R 2 P := by
    simpa only [R,div_eq_mul_inv,mul_comm,Pi.add_def,Pi.neg_def] using hp.add (hY.const_mul T⁻¹)
  have hs : MemLp S 2 P := hV.sub (hY.const_mul A)
  have hR : (∫ ω, R ω ^ 2 ∂P) ≤ I - 1/T := by
    have he : (∫ ω, -U ω * Y ω ∂P) = -1 := by simp only [neg_mul,integral_neg,h₁]
    unfold R
    rw [residual_score_square_eq hT.ne' hp hY he h₂]
    simp only [neg_sq]
    linarith only [hI]
  have hh := (integral_mul_cauchy_schwarz hr hs).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hR) (Real.sqrt_nonneg _))
  have uv : Mean P (∫ ω, U ω*V ω ∂P) (fun ω => U ω*V ω) := ⟨hU.integrable_mul hV,rfl⟩
  have yv : Mean P (∫ ω, Y ω*V ω ∂P) (fun ω => Y ω*V ω) := ⟨hY.integrable_mul hV,rfl⟩
  have uy : Mean P 1 (fun ω => U ω*Y ω) := ⟨hU.integrable_mul hY,h₁⟩
  have yy : Mean P T (fun ω => Y ω^2) := ⟨hY.integrable_sq,h₂⟩
  have hres : Mean P ((∫ ω, Y ω*V ω ∂P)/T - (∫ ω, U ω*V ω ∂P))
      (fun ω => R ω*S ω) := by
    have h := ((yv.div T).sub uv).add ((uy.sub (yy.div T)).scale A)
    rw [div_self hT.ne',sub_self,mul_zero,add_zero] at h
    refine h.congr fun ω => ?_
    dsimp [R,S]
    ring
  rw [hres.value] at hh
  dsimp [S] at hh
  linarith only [(abs_le.mp hh).1]

end
end Landau.Sharp
