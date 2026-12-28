module
public import Sharp.BlurEndpoint28
public import Sharp.ObservationLaw
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Blur

open Landau.Dynamics Landau.Velocity.Atom

variable {x y z : Space d} {α β q δ : ℝ}


def ratio (b s : ℝ) := Real.sqrt s / Real.sqrt b

theorem ratio_self (hb : 0 < b) : ratio b b = 1 :=
  div_self (Real.sqrt_pos.mpr hb).ne'

theorem stretch (d : ℕ) (hb : 0 < b) (hs : 0 < s) :
    MeasurePreserving (fun x => ratio b s • x) (normalNoise d b) (normalNoise d s) := by
  have := normalNoise_prob d hb
  have := normalNoise_prob d hs
  have hm : Measurable (fun x : Space d => ratio b s • x) := by fun_prop
  refine ⟨hm,?_⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have hf : Continuous f := f.continuous
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable,normalNoise,normalNoise,
    (gauss_density d hb).integral_formula,(gauss_density d hs).integral_formula,
    gaussian_substitution hb,gaussian_substitution hs]
  simp only [smul_smul,ratio,div_mul_cancel₀ _ (Real.sqrt_pos.mpr hb).ne']

theorem normal_first (hb : 0 < b) (i : Fin d) :
    Mean (normalNoise d b) 0 (fun z => z i) := by
  have hg := gauss_density d hb
  have ht := (mean_gauss_coord i hb).congr (g := fun z => gauss b z * z i)
    (fun _ => mul_comm _ _)
  exact ⟨hg.integrable_iff.mpr ht.integrable,(hg.integral_formula _).trans ht.value⟩

theorem normal_square (hb : 0 < b) (i : Fin d) :
    Mean (normalNoise d b) b (fun z => (z i)^2) := by
  have hg := gauss_density d hb
  have ht := (mean_gauss_pair i i hb).congr (g := fun z => gauss b z * (z i)^2)
    (fun _ => by ring)
  rw [ite_eq_left rfl] at ht
  exact ⟨hg.integrable_iff.mpr ht.integrable,(hg.integral_formula _).trans ht.value⟩

theorem normal_mem (hb : 0 < b) (i : Fin d) :
    MemLp (fun z => z i) 2 (normalNoise d b) :=
  (memLp_two_iff_integrable_sq (continuous_apply i).aestronglyMeasurable).mpr
    (normal_square hb i).integrable

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : Ω → Space d}

theorem product_stretch (P : Measure Ω) [IsProbabilityMeasure P]
    (d : ℕ) (hb : 0 < b) (hs : 0 < s) :
    MeasurePreserving (fun p : Ω × Space d => (p.1, ratio b s • p.2))
      (P.prod (normalNoise d b)) (P.prod (normalNoise d s)) := by
  have := normalNoise_prob d hb
  have := normalNoise_prob d hs
  have h := stretch d hb hs
  refine ⟨measurable_fst.prodMk (h.measurable.comp measurable_snd),?_⟩
  exact ((Measure.map_prod_map P (normalNoise d b) measurable_id h.measurable).symm.trans
    (by rw [Measure.map_id,h.map_eq]))

theorem observed [IsProbabilityMeasure μ] (hy : MeasurePreserving Y P μ)
    (a : ℝ) (hb : 0 < b) (hs : 0 < s) :
    MeasurePreserving (fun p : Ω × Space d => ratio b s • p.2 + a • Y p.1)
      (P.prod (normalNoise d b)) (law (logMix μ a s)) :=
  (observe_law hy a hs).comp (product_stretch P d hb hs)

#print axioms observed
#print axioms normal_square

end Blur

end
end Landau.Sharp
