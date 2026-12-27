module
public import Sharp.ChordBand
public import Sharp.ChordLaw
public import Sharp.ChordTest
public import Sharp.ClockTag
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


open Landau.Velocity.Atom
variable {δ β : ℝ}

/-- Reciprocal chord on the smallest and largest integrated diffusion widths. -/
def chordInfo (μ : Measure (Space d)) (δ β t : ℝ) (i : Fin d) :=
  (bandClock d δ t + bandClock d β t - Chord.meanWidth μ t i) /
    (bandClock d δ t * bandClock d β t)

theorem chord_top (hd : 2 ≤ d) (hs : Standard μ) (hδ : MinDiffusion μ δ) :
    δ < (d:ℝ)/order d ∧ (d:ℝ)/order d ≤ 2 ∧ ∀ i, diffusivity μ i ≤ (d:ℝ)/order d := by
  have h := order_pos hd
  have hr : (d:ℝ) = order d + 1 := by unfold order; ring
  have h2 : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  refine ⟨hδ.2.1.trans_lt ((lt_div_iff₀ h).mpr (by linarith)),
    (div_le_iff₀ h).mpr (by linarith),fun i => ?_⟩
  exact div_le_div_of_nonneg_right
    (sub_le_self _ (hs.diag_nonneg i)) h.le

variable [NeZero d]

theorem chord_weak (hd : 2 ≤ d) (hs : Standard μ)
    (hδ : MinDiffusion μ δ) (hβ : δ < β) (htop : β ≤ 2)
    (hu : ∀ i, diffusivity μ i ≤ β) (ht : 0 < t) (z : Space d) (i : Fin d)
    {φ : Space d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, 2*D i φ x - φ x^2 ∂tagLaw μ z t t) ≤ chordInfo μ δ β t i := by
  have h := Chord.standard_band hd hs hδ hβ htop hu ht i
  refine (h.weak (prescribed_cont μ) z hφ hc).trans_eq ?_
  have ha := h.minimum
  have hb := h.width
  have hb' : 0 < bandClock d β t := by linarith
  rw [Chord.cap,chordInfo,add_sub_cancel]
  field_simp
  ring

variable {ι : Type*} [Fintype ι] {A : Cloud ι d}

theorem chord_tag_test (hd : 2 ≤ d) (hs : Standard A.start)
    (hδ : MinDiffusion A.start δ) (hβ : δ < β) (htop : β ≤ 2)
    (hu : ∀ i, diffusivity A.start i ≤ β) (ht : 0 < t) (k : ι) (i : Fin d)
    {φ : Space d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, 2*D i φ x - φ x^2 ∂tagFlow A k t) ≤ chordInfo A.start δ β t i := by
  have he := (Cloud.tagged_branches hs hd zero_lt_one).tagged
    (Cloud.tagged_branches hs hd ht) hs hd k ht.le
  rw [tagFlow,he]
  exact chord_weak hd hs hδ hβ htop hu ht (A.z k) i hφ hc

theorem chord_tag_info (hd : 2 ≤ d) (hs : Standard A.start)
    (hδ : MinDiffusion A.start δ) (hβ : δ < β) (htop : β ≤ 2)
    (hu : ∀ i, diffusivity A.start i ≤ β) (ht : 0 < t) (k : ι) (i : Fin d)
    {u : Space d → ℝ} (hp : Prepared u) (he : tagFlow A k t = law u) :
    info u i ≤ chordInfo A.start δ β t i := by
  have : IsProbabilityMeasure (law u) := by
    rw [← he]
    exact ((Cloud.tagged_branches hs hd zero_lt_one k).1.prob t ht.le)
  refine compact_score_test_bound hp i _ fun φ hφ hc => ?_
  rw [← he]
  exact chord_tag_test hd hs hδ hβ htop hu ht k i hφ hc

#print axioms chord_weak
#print axioms chord_tag_info

end
end Landau.Sharp
