module
public import Sharp.ShiftActual28
public import Sharp.ChordTransport
public import Sharp.LinearPoint28
public import Sharp.ShiftEntropy28

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
open Landau.Velocity.Atom
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {d : ℕ} {μ : Measure (Space d)} {t s : ℝ}

namespace Shift

variable [NeZero d]

/-- The common-record realization of a translated tagged initial point. -/
def clockRay (E : Experiment d) (μ : Measure (Space d)) (t : ℝ)
    (x v : Space d) (s : ℝ) : Records d → Space d :=
  fun p => clockPosition E μ t (p, x + s • v)

/-- The velocity induced by changing the initial tagged point. -/
def clockRayVelocity (E : Experiment d) (μ : Measure (Space d)) (t : ℝ)
    (v : Space d) : Records d → Space d :=
  fun p => clockPosition E μ t (p,v) - clockPosition E μ t (p,0)

theorem clockRay_path (E : Experiment d) (μ : Measure (Space d)) (t : ℝ)
    (x v : Space d) (a b : ℝ) (p : Records d) :
    clockRay E μ t x v b p - clockRay E μ t x v a p =
      (b-a) • clockRayVelocity E μ t v p := by
  let F : Space d → Space d := fun z => clockPosition E μ t (p,z)
  dsimp [clockRay, clockRayVelocity, F]
  have hb : x + b • v = (x + a • v) + (b-a) • v := by module
  rw [hb]
  have h'' := E.flow_affine (clock_affine μ t) 1 p (x+a • v) ((b-a) • v) 1
  simp only [one_smul] at h''
  have hzero := E.flow_affine (clock_affine μ t) 1 p 0 v (b-a)
  have hz : clockPosition E μ t (p, (b-a) • v) - clockPosition E μ t (p,0) =
      (b-a) • (clockPosition E μ t (p,v) - clockPosition E μ t (p,0)) := by
    change E.flow (clock_affine μ t) 1 (p, (b-a) • v) -
      E.flow (clock_affine μ t) 1 (p,0) = (b-a) •
        (E.flow (clock_affine μ t) 1 (p,v) - E.flow (clock_affine μ t) 1 (p,0))
    simpa only [zero_add] using hzero
  change E.flow (clock_affine μ t) 1 (p, x+a • v+(b-a) • v) -
    E.flow (clock_affine μ t) 1 (p,x+a • v) = _
  rw [h'']
  exact hz

theorem clockRay_preserving (E : Experiment d) (hd : 2 ≤ d) (hs : Standard μ)
    (ht : 0 < t) (x v : Space d) (a : ℝ) :
    MeasurePreserving (clockRay E μ t x v a) E.P
      (law (logMix (tagResidualCurve μ 0 (x+a • v) t) 1 (bandClock d 0 t))) := by
  let z := x + a • v
  have hpoint := clock_point_law E μ z ht
  have hconst : MeasurePreserving (fun p : Records d => (p,z)) E.P
      (E.P.prod (Measure.dirac z)) := by
    refine ⟨measurable_id.prodMk measurable_const, ?_⟩
    rw [Measure.prod_dirac]
  have htag := hpoint.comp hconst
  have heq : tagLaw μ z t t = tagLaw μ z 1 t :=
    CommonLinear.mesh_independent hd hs (dirac_second z) ht zero_lt_one ht.le
  have hheat := CommonLinear.heat hd hs ⟨le_rfl, zero_le_one,
    hs.diffusivity_nonneg hd⟩ z zero_lt_one ht
  rw [heq, hheat] at htag
  change MeasurePreserving (fun p => clockPosition E μ t (p,z)) E.P _ at htag
  change MeasurePreserving (fun p => clockPosition E μ t (p,z)) E.P _
  simpa [z] using htag

theorem clockRay_deriv_from_diff (E : Experiment d) (hd : 2 ≤ d)
    (hs : Standard μ) (ht : 0 < t) (x v : Space d) (a c : ℝ)
    (hf : HasDerivAt (fun q => entropyAt (tagLaw μ (x+q • v) 1) t) c a) :
    c = workPair E.P (logMix (tagResidualCurve μ 0 (x+a • v) t) 1 (bandClock d 0 t))
      (clockRay E μ t x v a) (clockRayVelocity E μ t v) := by
  let β := bandClock d 0 t
  let R : ℝ → Measure (Space d) := fun q => tagResidualCurve μ 0 (x+q • v) t
  let X := clockRay E μ t x v
  let W := clockRayVelocity E μ t v
  let F : ℝ → ℝ := fun q => entropyAt (tagLaw μ (x+q • v) 1) t
  let H : ℝ → ℝ := fun u =>
    (F (u+a) - F a) + u^2 * speedSq E.P W / (2*β) +
      (-u * workPair E.P (logMix (R a) 1 β) (X a) W)
  have hβ : 0 < β := bandClock_pos_of_pos hd le_rfl zero_le_one ht
  have hlin := tagResidualSystem_linear_solution hs hd le_rfl (hs.diffusivity_nonneg hd)
  have hprob : ∀ q, IsProbabilityMeasure (R q) := fun q => (hlin (x+q • v)).prob t ht.le
  have hmom : ∀ q, SecondMoments (R q) := fun q => (hlin (x+q • v)).second t ht.le
  have hpres : ∀ q, MeasurePreserving (X q) E.P (law (logMix (R q) 1 β)) := by
    intro q
    simpa [X, R, β] using clockRay_preserving E hd hs ht x v q
  have hpath : ∀ p q w, X q w - X p w = (q-p) • W w := by
    intro p q w
    simpa [X, W] using clockRay_path E μ t x v p q w
  have hmin : IsLocalMin H 0 := by
    refine Filter.Eventually.of_forall fun u => ?_
    change H 0 ≤ H u
    have hdrop := logMix_path_drop hd β (a) (u+a) hβ hprob hmom X W hpath
      (hpres a) (hpres (u+a))
    have hmove0 : Moving.H (law (logMix (R a) 1 β)) = F a := by
      rw [← CommonLinear.heat hd hs ⟨le_rfl, zero_le_one,
        hs.diffusivity_nonneg hd⟩ (x+a • v) zero_lt_one ht]
      simp [F, Moving.H, entropyAt]
    have hmove1 : Moving.H (law (logMix (R (u+a)) 1 β)) = F (u+a) := by
      rw [← CommonLinear.heat hd hs ⟨le_rfl, zero_le_one,
        hs.diffusivity_nonneg hd⟩ (x+(u+a) • v) zero_lt_one ht]
      simp [F, Moving.H, entropyAt]
    rw [hmove0, hmove1] at hdrop
    have hdiff : u+a-a = u := by ring
    rw [hdiff] at hdrop
    simp [H]
    linarith only [hdrop]
  have hf' : HasDerivAt F c a := by simpa [F] using hf
  have hFa : HasDerivAt (fun u => F (u+a)) c 0 := by
    have hf'' : HasDerivAt F c (0+a) := by simpa using hf'
    convert hf''.comp 0 ((hasDerivAt_id' 0).add_const a) using 1
    · rfl
    · ring
  have hquad : HasDerivAt (fun u : ℝ => u^2 * speedSq E.P W / (2*β)) 0 0 := by
    simpa using (((hasDerivAt_id 0).pow 2).mul_const (speedSq E.P W)).div_const (2*β)
  have hlin' : HasDerivAt (fun u : ℝ => -u *
      workPair E.P (logMix (R a) 1 β) (X a) W)
      (-workPair E.P (logMix (R a) 1 β) (X a) W) 0 := by
    simpa using (hasDerivAt_id 0).neg.mul_const
      (workPair E.P (logMix (R a) 1 β) (X a) W)
  have hH : HasDerivAt H
      (c-workPair E.P (logMix (R a) 1 β) (X a) W) 0 := by
    convert ((hFa.sub_const (F a)).add hquad).add hlin' using 1
    ring
  have hz := hmin.hasDerivAt_eq_zero hH
  linarith only [hz]

theorem dilation_score (E : Experiment d) (hd : 2 ≤ d) (hs : Standard μ)
    (ht : 0 < t) (ht' : t ≤ 1/2) (x : Space d) (j : Fin d)
    (a : ℝ) (ha : 0 ≤ a) :
    deriv (dilation μ j t x) a =
      workPair E.P (logMix (tagResidualCurve μ 0
        (x j • e j + a • off j x) t) 1 (bandClock d 0 t))
        (clockRay E μ t (x j • e j) (off j x) a)
        (clockRayVelocity E μ t (off j x)) := by
  have hdif := Shift.dilation_diff hd hs ht ht' j x ha
  have hder : HasDerivAt (fun q => dilation μ j t x q)
      (deriv (dilation μ j t x) a) a := hdif.hasDerivAt
  have hmain := clockRay_deriv_from_diff E hd hs ht (x j • e j) (off j x) a
    (deriv (dilation μ j t x) a) ?_
  · simpa [dilation, off] using hmain
  · convert hder using 1
    simp [dilation, off]

end Shift
end
end Landau.Sharp
