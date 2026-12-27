module
public import Sharp.ChordSmoothing
public import Sharp.SpreadLimit
public import Sharp.ScoreCoordinate
public import Sharp.ProjectedWork
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : Ω → Space d} {U : Channel d → Ω → ℝ}

theorem TestCap.optimal {i : Fin d} {B : ℝ} (h : TestCap (ν t) i B)
    (hv : MomentFlow ν) (ht : 0 < t)
    (hy : MeasurePreserving Y P (ν t)) (hu : WeakScores P Y U)
    (hc : scoreCost P (prescribed (ν 0) t) 1 U = dissipationAt ν t + d) :
    (∫ w, U (.inl i) w ^ 2 ∂P) ≤ B := by
  have := (hv.normal t ht.le).prob
  let I := ∫ w, U (.inl i) w ^ 2 ∂P
  have hl := (spread_vanishes hv ht hy hu hc i).const_sub I
  rw [sub_zero] at hl
  apply le_of_tendsto hl
  filter_upwards with n
  change I-(I-(regR n)^2*info (logMix (ν t) (regR n) (regS n)) i) ≤ B
  rw [sub_sub_cancel]
  exact h.mix_info (hv.normal t ht.le).toSecondMoments
    (rescaling_reg n).1 (rescaling_reg n).2.1

/-- A directional estimate for the optimal translation scores of an actual
moment flow. No smoothness, atomicity or non-degeneracy is assumed at zero. -/
theorem chord_physical (hv : MomentFlow ν) (he : ν 0 = μ) (ht : 0 < t)
    (hy : MeasurePreserving Y P (ν t)) (hu : WeakScores P Y U)
    (hc : scoreCost P (prescribed (ν 0) t) 1 U = dissipationAt ν t + d)
    {δ β : ℝ} (hδ : MinDiffusion μ δ) (hβ : δ < β) (htop : β ≤ 2)
    (hm : ∀ i, diffusivity μ i ≤ β) (i : Fin d) :
    (∫ w, U (.inl i) w ^ 2 ∂P) ≤ chordInfo μ δ β t i := by
  have hd := hv.dim
  have : NeZero d := ⟨by omega⟩
  exact (chord_measure_test hv he hδ hβ htop hm ht i).optimal hv ht hy hu hc

omit [IsProbabilityMeasure P] in
theorem projected_optimum {F X W : Ω → ℝ} {T R S I : ℝ}
    (hT : 0 < T) (hf : MemLp F 2 P) (hx : MemLp X 2 P) (hw : MemLp W 2 P)
    (h₁ : (∫ p, F p*X p ∂P) = 1) (ht : (∫ p, X p^2 ∂P) = T)
    (hr : (∫ p, X p*W p ∂P) = R) (hs : (∫ p, W p^2 ∂P) = S)
    (hi : (∫ p, F p^2 ∂P) ≤ I) :
    (∫ p, F p*W p ∂P) ≤ R/T + Real.sqrt (I-1/T)*Real.sqrt (S-R^2/T) := by
  have hv := projected_work hT hf hx hw h₁ ht hi (R/T)
  have hu : Mean P S (fun p => W p^2) := ⟨hw.integrable_sq,hs⟩
  have ht' : Mean P T (fun p => X p^2) := ⟨hx.integrable_sq,ht⟩
  have hr' : Mean P R (fun p => X p*W p) := ⟨hx.integrable_mul hw,hr⟩
  have he : Mean P (S-R^2/T) (fun p => (W p - R/T*X p)^2) := by
    refine (((hu.sub (hr'.scale (2*(R/T)))).add (ht'.scale ((R/T)^2))).change_value ?_).congr
      (fun p => by ring)
    field_simp
    ring
  rwa [hr,he.value] at hv

#print axioms chord_physical
#print axioms projected_optimum

end
end Landau.Sharp
