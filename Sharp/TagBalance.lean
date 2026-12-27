module
public import Sharp.TagFields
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

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Y V : Ω → Space d} {φ u : Space d → ℝ} {M : Space d}

def tagPairing (P : Measure Ω) (Y : Ω → Space d) (M : Space d)
    (U : Channel d → Ω → ℝ) (φ : Space d → ℝ) :=
  ∑ c : Channel d, weights M (order d) c * ∫ p, X c φ (Y p)*U c p ∂P

def TagTest (P : Measure Ω) (Y V : Ω → Space d) (M : Space d)
    (U : Channel d → Ω → ℝ) (φ : Space d → ℝ) : Prop :=
  tagPairing P Y M U φ = workPair P φ Y Y + workPair P φ Y V

variable [IsProbabilityMeasure P]

theorem TagFields.tag_compact (hu : TagFields u) (hy : MeasurePreserving Y P (law u))
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (he : pairing (law u) (Velocity.backward M φ) = workPair P φ Y V) :
    TagTest P Y V M (tagScore Y u) φ := by
  have := clock_map_prob hy
  have hi (c : Channel d) : MemLp (X c φ) 2 (law u) :=
    (smooth_X c hφ).continuous.memLp_of_hasCompactSupport (compact_X c hc)
  have hj (c : Channel d) : Integrable (X c (X c φ)) (law u) :=
    (smooth_X c (smooth_X c hφ)).continuous.integrable_of_hasCompactSupport
      (compact_X c (compact_X c hc))
  have ha (c : Channel d) : Mean (law u)
      (∫ p, X c φ (Y p) * tagScore Y u c p ∂P) (X c (X c φ)) :=
    ⟨hj c,(hu.test hy c (smooth_X c hφ) (hi c) (hj c)).value.symm⟩
  have hb (i : Fin d) : Mean (law u) (∫ p, D i φ (Y p)*Y p i ∂P)
      (fun x => x i * D i φ x) := by
    have hp : Integrable (fun x => x i * D i φ x) (law u) :=
      (hu.second.velocity i).integrable_mul (hi (.inl i))
    have hm : Mean (law u) (∫ x, x i*D i φ x ∂law u) (fun x => x i*D i φ x) := ⟨hp,rfl⟩
    refine hm.change_value ?_
    exact (hm.preserving hy).value.symm.trans (integral_congr_ae
      (ae_of_all _ fun _ => mul_comm _ _))
  have hk : Mean (law u) (tagPairing P Y M (tagScore Y u) φ - workPair P φ Y Y)
      (Velocity.backward M φ) :=
    (Mean.univ (fun c => (ha c).scale (weights M (order d) c))).sub (Mean.univ hb)
  unfold TagTest
  exact sub_eq_iff_eq_add'.mp (hk.value.symm.trans he)

variable {ι : Type*} [Fintype ι] [NeZero d] {E : Experiment d} {A : Cloud ι d}

theorem tagFlow_deriv (hd : 2 ≤ d) (hs : Standard A.start) (ht : 0 < t)
    (k : ι) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    HasDerivAt (fun s => pairing (tagFlow A k s) φ)
      (pairing (tagFlow A k t) (Velocity.backward (prescribed A.start t) φ)) t := by
  have hh := (Walk.physical_affine A.start).controlled.deriv (dirac_second (A.z k))
    zero_lt_one hφ hc ht
  have hp : (Walk.physical A.start).op t φ = Velocity.backward (prescribed A.start t) φ :=
    maxwell_op hd _ (hs.prescribed_allowed hd ht.le) hφ
  rw [hp] at hh
  exact hh

theorem ClockDerivative.tag_test {U : World d → Space d}
    (h : ClockDerivative E A.start t U) (hv : MomentFlow ν)
    (he : ν 0 = A.start) (ht : 0 < t) (k : ι)
    (hu : TagFields u) (hk : tagFlow A k t = law u)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    TagTest (A.atAtom E k) (clockPosition E A.start t) U
      (prescribed A.start t) (tagScore (clockPosition E A.start t) u) φ := by
  have hs : Standard A.start := he ▸ hv.normal 0 le_rfl
  have := clock_atAtom_prob E A k
  have hm := h.tagged hv he ht k
  have h₁ := tangent_test hm ht (fun s h' =>
    ((Cloud.tagged_branches hs hv.dim zero_lt_one k).1.second s h'.le)) hφ hc
    (tagFlow_deriv hv.dim hs ht k hφ hc)
  have hy := hm.1
  rw [hk] at hy h₁
  exact hu.tag_compact hy hφ hc h₁

#print axioms ClockDerivative.tag_test

end
end Landau.Sharp
