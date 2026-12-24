module

public import Landau.AtomConditional
public import Landau.WellPosed
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

@[expose] public section

/-! A tagged atom may be replaced by any other linear solution with
the same start and the prescribed coefficients. The mixture still has
the same nonlinear initial value problem. Positivity of the tagged
weight and uniqueness of that problem identify its conditional law. -/

namespace Landau.Velocity.Atom
open MeasureTheory Set Filter Topology Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h t : ℝ}

variable {ι : Type*} [Fintype ι]


theorem time_sum {F G : ι → ℝ → ℝ} (c : ι → ℝ) (he : ∀ i, TimeEquation (F i) (G i)) :
    TimeEquation (fun t => ∑ i, c i * F i t) (fun t => ∑ i, c i * G i t) := by
  intro η hη
  have hh := Mean.univ fun i => (he i η hη).scale (c i)
  simp only [mul_zero,Finset.sum_const_zero] at hh
  refine hh.congr fun t => ?_
  simp only [weakIntegrand,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

namespace Cloud
variable {A : Cloud ι d} {M : ℝ → Fin d → ℝ} {m n : ι → Curve d}

def mixture (A : Cloud ι d) (m : ι → Curve d) : Curve d :=
  fun t => A.combine (fun i => m i t)

theorem pairing_mixture (A : Cloud ι d) (hm : ∀ i, LinearLaw M (m i))
    {φ : Space d → ℝ} (hf : Continuous φ) (hc : HasCompactSupport φ) (ht : 0 ≤ t) :
    pairing (A.mixture m t) φ = ∑ i, A.p i * pairing (m i t) φ := by
  have : ∀ i, IsProbabilityMeasure (m i t) := fun i => (hm i).prob _ ht
  exact A.integral_combination (m := fun i => m i t)
    (fun _ => hf.integrable_of_hasCompactSupport hc)

theorem mixture_linear (A : Cloud ι d) (hd : 2 ≤ d) (hm : ∀ i, LinearLaw M (m i)) :
    LinearLaw M (A.mixture m) := by
  refine ⟨hd,?_,?_,?_,?_,?_⟩
  · intro t ht
    have : ∀ i, IsProbabilityMeasure (m i t) := fun i => (hm i).prob _ ht
    exact A.probability (fun i => m i t)
  · intro t ht
    have : ∀ i, IsProbabilityMeasure (m i t) := fun i => (hm i).prob _ ht
    exact moments_of_weight (A.combination_integrable
      (m := fun i => m i t) (fun i => integrable_weight ((hm i).second _ ht)))
  · intro b hb
    choose C hC using fun i => (hm i).bounded b hb
    refine ⟨∑ i, A.p i * C i,fun t ht => ?_⟩
    rw [mixture,A.integral_combination (m := fun i => m i t)
      (fun i => ((hm i).second t ht.1).total.integrable)]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hC i t ht) (A.positive i).le
  · intro φ hf hc
    refine (continuousOn_finsetSum Finset.univ fun i _ =>
      (continuousOn_const (c := A.p i)).mul ((hm i).cont φ hf hc)).congr ?_
    exact fun _ ht => A.pairing_mixture hm hf hc ht
  · intro φ hf hc
    refine (time_sum A.p (fun i => (hm i).equation φ hf hc)).congr_on ?_ ?_
    · exact fun _ ht => (A.pairing_mixture hm hf.continuous hc ht).symm
    · exact fun t ht => (A.pairing_mixture hm (smooth_backward (M t) hf).continuous
        (compact_backward (M t) hc) ht).symm

def Branches (A : Cloud ι d) (m : ι → Curve d) : Prop :=
  ∀ i, LinearLaw (prescribed A.start) (m i) ∧ m i 0 = Measure.dirac (A.z i)

theorem Branches.mixture_flow (hm : A.Branches m) (hs : Standard A.start) (hd : 2 ≤ d) :
    MomentFlow (A.mixture m) ∧ A.mixture m 0 = A.start := by
  have he : A.mixture m 0 = A.start :=
    congrArg A.combine (funext fun i => (hm i).2)
  refine ⟨LinearMoments.momentFlow ?_ (he.symm ▸ hs),he⟩
  rw [he]
  exact A.mixture_linear hd fun i => (hm i).1

theorem Branches.mix_eq (hm : A.Branches m) (hn : A.Branches n)
    (hs : Standard A.start) (hd : 2 ≤ d) (ht : 0 ≤ t) : A.mixture m t = A.mixture n t := by
  obtain ⟨h,h₀⟩ := hm.mixture_flow hs hd
  obtain ⟨k,k₀⟩ := hn.mixture_flow hs hd
  exact h.unique k (h₀.trans k₀.symm) ht

theorem Branches.tagged (hm : A.Branches m) (hn : A.Branches n) (hs : Standard A.start)
    (hd : 2 ≤ d) (i : ι) (ht : 0 ≤ t) : m i t = n i t := by
  classical
  let l := fun j => if j = i then n j else m j
  have hl : A.Branches l := by
    intro j
    unfold l
    split
    · exact hn j
    · exact hm j
  have := (hm i).1.prob _ ht
  have := (hn i).1.prob _ ht
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro φ
  have hf : Continuous (fun x => φ x) := φ.continuous
  have hc : HasCompactSupport (fun x => φ x) := φ.2
  have he := congrArg (fun μ => pairing μ (fun x => φ x)) (hm.mix_eq hl hs hd ht)
  rw [A.pairing_mixture (fun j => (hm j).1) hf hc ht,
    A.pairing_mixture (fun j => (hl j).1) hf hc ht,← sub_eq_zero,← Finset.sum_sub_distrib] at he
  rw [Finset.sum_eq_single i (fun j _ hji => by simp [l,hji]) (by simp)] at he
  simp only [l,ite_true,← mul_sub] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (A.positive i).ne')

end Cloud


end
end Landau.Velocity.Atom
