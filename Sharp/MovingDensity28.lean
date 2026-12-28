module
public import Landau.AtomEntropy
public import Landau.PreparedClosed
public import Landau.EntropyFrame
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Moving

open Landau.Velocity.Atom

variable {j i k : Fin d} {v w : Space d}


open Landau.Velocity.LocalLimit
variable {u f : Space d → ℝ}

def H (μ : Measure (Space d)) := ∫ x, entropyIntegrand (canonicalDensity μ) x

theorem H_eq (hf : Density f) (he : μ = densityMeasure f) :
    H μ = ∫ x, entropyIntegrand f x := by
  apply integral_congr_ae
  filter_upwards [hf.canonical_ae he] with x hx
  simp only [entropyIntegrand,hx]

theorem H_integrable (hf : Density f) (he : μ = densityMeasure f)
    (hi : Integrable (entropyIntegrand f)) :
    Integrable (entropyIntegrand (canonicalDensity μ)) := by
  refine hi.congr ?_
  filter_upwards [hf.canonical_ae he] with x hx
  simp only [entropyIntegrand,hx]

variable [IsProbabilityMeasure (law u)]

theorem density (hu : Prepared u) : Density (densityOf u) := by
  have hi := (law_integrable hu.smooth).mp
    (integrable_const (μ := law u) (1:ℝ))
  refine ⟨?_,fun _ => (Real.exp_pos _).le⟩
  change Integrable (fun x => Real.exp (u x))
  simpa only [mul_one] using hi

theorem entropy_eq (hu : Prepared u) (he : ν t = law u) :
    entropyAt ν t = ∫ x, u x ∂law u := by
  change H (ν t) = _
  rw [H_eq (density hu) he,law_integral hu.smooth]
  simp only [entropyIntegrand,densityOf,Real.log_exp]

theorem unit (hu : Prepared u) : (∫ x, densityOf u x) = 1 := by
  rw [← (density hu).mass_eq]
  change mass (law u) = 1
  simp [mass]

theorem density_bv (hu : Prepared u) :
    ∃ C, BVBound (densityOf u) C := by
  let F := fun i => ∫ x, |D i (densityOf u) x|
  refine ⟨∑ i, F i,density hu,?_,(unit hu).le,?_,?_⟩
  · change ContDiff ℝ ∞ (fun x => Real.exp (u x))
    exact hu.smooth.exp
  · intro i
    have hi := (law_integrable hu.smooth).mp ((hu.score i).integrable (by norm_num))
    rw [show D i (densityOf u) = (fun x => Real.exp (u x) * D i u x) from
      funext fun x => D_exp i x hu.smooth]
    exact hi
  intro i
  exact Finset.single_le_sum (f := F) (fun k _ => integral_nonneg (fun _ => abs_nonneg _))
    (Finset.mem_univ i)

theorem integrable_log (hd : 2 ≤ d) (hu : Prepared u) : Integrable u (law u) := by
  obtain ⟨C,hC⟩ := density_bv hu
  obtain ⟨p,L,hp,_,hL⟩ := BVBound.uniform_power hd C
  have hm : SecondMoments (law u) := ⟨hu.velocity⟩
  have hs : Moment (densityOf u) (∫ x, densityOf u x * r2 x) :=
    ⟨density hu,(law_integrable hu.smooth).mp hm.total.integrable,le_rfl⟩
  have hi := (entropy_control hs (hL _ hC)).integrable_entropy hp.symm.lt
  apply (law_integrable hu.smooth).mpr
  change Integrable (fun x => Real.exp (u x)*Real.log (Real.exp (u x))) at hi
  simpa only [Real.log_exp] using hi

#print axioms integrable_log
#print axioms entropy_eq

end Moving

end
end Landau.Sharp
