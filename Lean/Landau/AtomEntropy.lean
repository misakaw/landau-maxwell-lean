module

public import Landau.AtomStrong
public import Landau.EntropyContinuity

@[expose] public section

/-! Entropy of a finite partition after anisotropic rescaling. The converse
change of variables recovers integrability of the original entropy as well. -/
namespace Landau.Velocity.Atom
open MeasureTheory Set Filter Topology Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 470000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h t : ℝ}

variable {ι : Type*} [Fintype ι]

open LocalLimit
variable {f : Space d → ℝ} {p L M : ℝ}

theorem entropy_control (hm : Moment f M) (hp : PowerControl f p L) :
    EntropyControl f p L M :=
  ⟨hm.integrable,hm.nonneg,hp,by simpa only [mul_comm] using hm.second,
    by simpa only [mul_comm] using hm.bound⟩

theorem integrable_of_scale (μ : Measure (Space d)) (z : Space d) (hh : 0 < h)
    (hi : Integrable (fun x => jac μ h * f (fromAtom μ z h x))) : Integrable f := by
  have hp := jac_pos μ hh
  have hu : Integrable f ((volume : Measure (Space d)).map (fromAtom μ z h)) :=
    (from_embedding μ z hh).integrable_map_iff.mpr
      ((integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hp.ne') _).mp hi)
  rw [volume_map μ z hh,integrable_smul_measure
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr hp)).ne' ENNReal.ofReal_ne_top] at hu
  exact hu

def adjusted (μ : Measure (Space d)) (h : ℝ) (f : Space d → ℝ) (v : Space d) :=
  entropyIntegrand f v + Real.log (jac μ h) * f v

namespace Cloud
variable (A : Cloud ι d)

theorem entropy_piece (i : ι) (hh : 0 < h) (f : Space d → ℝ) :
    entropyIntegrand (A.piece i h f) =
    fun x => jac A.start h * (A.cell h i).indicator (adjusted A.start h f)
      (fromAtom A.start (A.z i) h x) := by
  funext x
  unfold entropyIntegrand piece
  by_cases hx : x ∈ A.region h i
  · rw [indicator_of_mem hx,indicator_of_mem (show fromAtom A.start (A.z i) h x ∈
      A.cell h i from hx)]
    unfold adjusted entropyIntegrand profile
    by_cases hz : f (fromAtom A.start (A.z i) h x) = 0
    · simp [hz]
    rw [Real.log_mul (jac_pos A.start hh).ne' hz]
    ring
  rw [indicator_of_notMem hx,indicator_of_notMem (show fromAtom A.start (A.z i) h x ∉
    A.cell h i from hx)]
  simp

theorem entropy_partition (hh : 0 < h) (hf : Density f) (hm : (∫ v, f v) = 1)
    (hi : ∀ i, Integrable (entropyIntegrand (A.piece i h f))) :
    Integrable (entropyIntegrand f) ∧
    (∑ i, ∫ x, entropyIntegrand (A.piece i h f) x) =
      (∫ v, entropyIntegrand f v) + Real.log (jac A.start h) := by
  have hcell (i : ι) : Integrable ((A.cell h i).indicator (adjusted A.start h f)) := by
    apply integrable_of_scale A.start (A.z i) hh
    rw [← A.entropy_piece i hh f]
    exact hi i
  have hg : Integrable (adjusted A.start h f) := by
    apply (integrable_finsetSum Finset.univ (fun i _ => hcell i)).congr
    exact ae_of_all _ fun v => A.partition h v _
  have he : Integrable (entropyIntegrand f) := by
    apply (hg.sub (hf.integrable.const_mul (Real.log (jac A.start h)))).congr
    exact ae_of_all _ fun v => add_sub_cancel_right _ _
  refine ⟨he,?_⟩
  simp_rw [A.entropy_piece _ hh f,integral_scale _ _ hh]
  rw [A.integral_partition h hg]
  unfold adjusted
  rw [integral_add he (hf.integrable.const_mul _),integral_const_mul,hm,mul_one]

end Cloud

end
end Landau.Velocity.Atom
