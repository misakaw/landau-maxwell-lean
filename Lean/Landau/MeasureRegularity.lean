module

public import Landau.MassHolder
public import Landau.SharpComparison
public import Landau.WeakApproximation

@[expose] public section

/-!
# Positive-time regularization of measure solutions

Uniform power bounds give a common modulus of absolute continuity on
open sets. Portmanteau passes it to the weak limit. This argument uses
no compact embedding and works with singular initial velocity laws.
-/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {d : ℕ} {f : Space d → ℝ} {C L p B : ℝ}

open Dynamics
variable {μ : Measure (Space d)} {ν : Curve d} {t u : ℝ}

theorem ac_of_power [IsProbabilityMeasure μ] (hp : Real.HolderConjugate d p)
    (hl : 0 ≤ L) (hu : ∀ n, PowerControl (mix μ (regR n) (regS n)) p L) :
    μ ≪ volume := by
  apply ac_of_small_open hp.pos (L ^ (1/p)) (by positivity)
  intro U hU hfin
  have he := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (mixProb_limit μ) hU
  refine he.trans (liminf_le_of_frequently_le (Eventually.frequently ?_))
  exact Eventually.of_forall fun n => (hu n).small_set
    (density_mix _ (rescaling_reg n).2.1) hp hU.measurableSet hfin

theorem MomentFlow.ac (h : MomentFlow ν) (hS : StaticEstimate d) (ht : 0 < t) :
    ν t ≪ volume := by
  let _ := (h.normal t ht.le).prob
  obtain ⟨_,_,hp,hl,hu⟩ := h.uniform_power hS ht
  exact ac_of_power hp hl fun n => hu _ _ (rescaling_reg n)

theorem MomentFlow.canonical (h : MomentFlow ν) (hS : StaticEstimate d) (ht : 0 < t) :
    Density (canonicalDensity (ν t)) ∧ ν t = densityMeasure (canonicalDensity (ν t)) := by
  let _ := h.finite t ht.le
  exact canonical_density (h.ac hS ht)

theorem MomentFlow.positive_cap (h : MomentFlow ν) (hS : StaticEstimate d) (ht : 0 < t)
    (hf : Density f) (he : ν t = densityMeasure f) :
    closedD f ≤ ENNReal.ofReal (128*d / (Real.exp (2*t)-1)) := by
  have hn := h.normal t ht.le
  have hi := hf.closedD_limit (he ▸ hn) h.dim
  apply le_of_tendsto hi
  refine Eventually.of_forall fun n => ?_
  rw [regDensity,← he,hn.closedD_mix h.dim (rescaling_reg n)
    (hn.prepared_mix _ (rescaling_reg n).2.1)]
  exact ENNReal.ofReal_le_ofReal (h.smoothed_cap hS (rescaling_reg n) ht)

theorem MomentFlow.regular (h : MomentFlow ν) (hS : StaticEstimate d) (ht : 0 < t) :
    Density (canonicalDensity (ν t)) ∧ ν t = densityMeasure (canonicalDensity (ν t)) ∧
    closedD (canonicalDensity (ν t)) ≤ ENNReal.ofReal (128*d / (Real.exp (2*t)-1)) ∧
    closedD (canonicalDensity (ν t)) ≠ ⊤ := by
  obtain ⟨hf,he⟩ := h.canonical hS ht
  have hh := h.positive_cap hS ht hf he
  exact ⟨hf,he,hh,ne_top_of_le_ne_top ENNReal.ofReal_ne_top hh⟩

theorem MomentFlow.canonical_decay (h : MomentFlow ν) (hS : StaticEstimate d)
    (hu : 0 < u) (ht : u ≤ t) :
    closedD (canonicalDensity (ν t)) ≤
      extendedDecayProfile (128*d) (t-u) (closedD (canonicalDensity (ν u))) := by
  rcases ht.eq_or_lt with he|hl
  · rw [he,sub_self,extended_zero]
  obtain ⟨hf,hf'⟩ := h.canonical hS hu
  obtain ⟨hg,hg'⟩ := h.canonical hS (hu.trans hl)
  exact h.decay hS hu.le hl hf hg hf' hg'

theorem MomentFlow.canonical_exponential (h : MomentFlow ν) (hS : StaticEstimate d)
    (hu : 0 < u) (ht : u ≤ t) :
    closedD (canonicalDensity (ν t)) ≤
      ENNReal.ofReal (Real.exp (-2*(t-u))) * closedD (canonicalDensity (ν u)) := by
  have hd := h.dim
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  exact (h.canonical_decay hS hu ht).trans
    (extended_exponential (by positivity) (sub_nonneg.mpr ht) _)

end
end Landau.Velocity
