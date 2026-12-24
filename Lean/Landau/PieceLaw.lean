module

public import Landau.ConditionalLimit
public import Landau.Realization

@[expose] public section

/-! Identification of the density obtained by compactness. The weight
pᵢ is part of the measure and hence part of its entropy. -/

namespace Landau.Velocity.Atom
open MeasureTheory Set Filter Topology Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h t : ℝ}

variable {ι : Type*} [Fintype ι]


open LocalLimit

theorem test_gap_bound {f g φ : Space d → ℝ} {B : ℝ}
    (hf : Integrable f) (hg : Integrable g) (hφ : Continuous φ) (hb : ∀ x, ‖φ x‖ ≤ B) :
    dist (∫ x, f x * φ x) (∫ x, g x * φ x) ≤ LocalLimit.gap f g * B := by
  have hi : Integrable (fun x => f x * φ x) :=
    hf.mul_bdd hφ.aestronglyMeasurable (ae_of_all _ hb)
  have hj : Integrable (fun x => g x * φ x) :=
    hg.mul_bdd hφ.aestronglyMeasurable (ae_of_all _ hb)
  rw [dist_eq_norm,← integral_sub hi hj,LocalLimit.gap,← integral_mul_const]
  apply norm_integral_le_of_norm_le ((hf.sub' hg).abs.mul_const B)
  refine ae_of_all _ fun x => ?_
  rw [← sub_mul,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)

theorem test_gap_limit {f φ : Space d → ℝ} {F G : ℝ → Space d → ℝ}
    (ha : AgreesLocally (𝓝[>] (0:ℝ)) F G)
    (hf : Integrable f) (hg : ∀ᶠ t in 𝓝[>] (0:ℝ), Integrable (G t))
    (hl : Tendsto (fun t => LocalLimit.gap (G t) f) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun t => ∫ x, F t x * φ x) (𝓝[>] (0:ℝ)) (𝓝 (∫ x, f x * φ x)) := by
  obtain ⟨B,hb⟩ := hc.exists_bound_of_continuous hφ
  obtain ⟨R,hr⟩ := hc.isCompact.isBounded.subset_closedBall 0
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have h := ((hl.mul_const B).eventually (gt_mem_nhds (show 0*B < ε by simpa)))
  filter_upwards [hg,ha R,h] with t hi hu ht
  have hx : (fun x => F t x * φ x) = (fun x => G t x * φ x) := by
    funext x
    by_cases hs : x ∈ tsupport φ
    · rw [hu (hr hs)]
    simp [image_eq_zero_of_notMem_tsupport hs]
  rw [hx]
  exact (test_gap_bound hi hf hφ hb).trans_lt ht

namespace Cloud
variable [NeZero d] {E : Experiment d} {A : Cloud ι d}

def pieceLaw (E : Experiment d) (A : Cloud ι d) (i : ι) :=
  ENNReal.ofReal (A.p i) • E.P.map (E.path (localModel A.start (A.z i) 0) 1)

theorem pieceLaw_eq (E : Experiment d) (A : Cloud ι d) (i : ι) :
    pieceLaw E A i = ENNReal.ofReal (A.p i) • localLaw A.start (A.z i) 0 := by
  rw [pieceLaw,local_law]

instance pieceLaw_finite (E : Experiment d) (A : Cloud ι d) (i : ι) :
    IsFiniteMeasure (pieceLaw E A i) := by
  constructor
  rw [pieceLaw_eq,smul_apply,smul_eq_mul,measure_univ,mul_one]
  exact ENNReal.ofReal_lt_top

theorem pieceLaw_mass (E : Experiment d) (A : Cloud ι d) (i : ι) :
    mass (pieceLaw E A i) = A.p i := by
  rw [pieceLaw_eq,mass,Measure.real,smul_apply,smul_eq_mul,measure_univ,mul_one,
    ENNReal.toReal_ofReal (A.positive i).le]

theorem JointScaling.piece_law (he : JointScaling E A)
    (hv : MomentFlow (E.pathLaw A.start)) (i : ι) {f : Space d → ℝ} (hf : Density f)
    (hg : ∀ᶠ t in 𝓝[>] (0:ℝ), Integrable (A.restricted (E.pathLaw A.start) i t))
    (hl : Tendsto (fun t => LocalLimit.gap (A.restricted (E.pathLaw A.start) i t) f)
        (𝓝[>] (0:ℝ)) (𝓝 0)) : pieceLaw E A i = densityMeasure f := by
  let _ := hf.finite
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro φ
  have hφ : Continuous (fun x => φ x) := φ.continuous
  have hc : HasCompactSupport (fun x => φ x) := φ.2
  have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), Density (slice (E.pathLaw A.start) t) ∧
      densityMeasure (slice (E.pathLaw A.start) t) = A.combined t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨hf',he'⟩ := hv.canonical (static_estimate hv.dim) ht
    exact ⟨hf',he'.symm.trans (he.mixture_law ht)⟩
  have hh := test_gap_limit (A.agreement (E.pathLaw A.start) i) hf.integrable hg hl hφ hc
  rw [pieceLaw_eq,integral_smul_measure,ENNReal.toReal_ofReal (A.positive i).le,smul_eq_mul,
    hf.integral_formula]
  exact tendsto_nhds_unique (A.profile_weak i hu hφ hc) hh

end Cloud


end
end Landau.Velocity.Atom
