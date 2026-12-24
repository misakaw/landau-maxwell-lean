module

public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Landau.AtomCloud

@[expose] public section

/-! Disintegration at the starting atom for the constructed law.
All components are genuine probability measures. -/

namespace Landau.Velocity.Atom
open MeasureTheory Set Filter Topology Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h t : ℝ}

variable {ι : Type*} [Fintype ι]


namespace Cloud
variable (A : Cloud ι d) (U : System d) (δ : ℝ)

theorem push_combination (m : ι → Measure (Space d)) (k : ℕ) :
    push (U.step δ k) (A.combine m) = A.combine (fun i => push (U.step δ k) (m i)) := by
  simp only [push,fun i => A.map_combination m (U.step_meas δ k i)]
  simp only [Measure.sum_fintype,combine,Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem law_combination (m : ι → Measure (Space d)) (k : ℕ) :
    U.law (A.combine m) δ k = A.combine (fun i => U.law (m i) δ k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [U.law_succ,ih,A.push_combination]
    rfl

end Cloud

theorem Compatible.project_law (hz : Compatible μ z) (hh : 0 < h) (n k : ℕ) :
    ((localSystem μ z h).law (Measure.dirac 0) (mesh 1 n) k).map (fromAtom μ z h) =
      (physical μ).law (Measure.dirac z) (mesh h n) k := by
  have hm : mesh h n = h * mesh 1 n := by simp [mesh]
  rw [System.law,project ((localSystem μ z h).step_meas _)
    ((physical μ).step_meas (h*mesh 1 n)) (fromAtom_smooth μ z h).continuous.measurable
    (hz.step_eq hh _),Measure.map_dirac,fromAtom_zero,hm]
  rfl

variable [NeZero d] {φ : Space d → ℝ}

def component (μ : Measure (Space d)) (h : ℝ) (z : Space d) :=
  (localLaw μ z h).map (fromAtom μ z h)

instance component_prob (μ : Measure (Space d)) (h : ℝ) (z : Space d) :
    IsProbabilityMeasure (component μ h z) :=
  (Measure.isProbabilityMeasure_map_iff (fromAtom_smooth μ z h).continuous.aemeasurable).mpr (local_prob μ z h)

theorem Compatible.test_component (hz : Compatible μ z) (hh : h ∈ Ioc (0:ℝ) 1)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun n => pairing ((physical μ).law (Measure.dirac z) (mesh h n) (n+1)) φ)
      refineNat (𝓝 (pairing (component μ h z) φ)) := by
  obtain ⟨B,hb⟩ := hc.exists_bound_of_continuous hφ
  obtain ⟨C,hp,hl⟩ := (parametric μ z).local_control
  have hg := (parametric μ z).growth hp hl (show h ∈ Icc (0:ℝ) 1 from ⟨hh.1.le,hh.2⟩)
  have hm := (fromAtom_smooth μ z h).continuous
  have ht := hg.end_limit (dirac_second 0) zero_lt_one (hφ.comp hm) (fun x => hb (fromAtom μ z h x))
  rw [pairing,component,integral_map hm.aemeasurable hφ.aestronglyMeasurable]
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [← hz.project_law hh.1,pairing,pairing,integral_map hm.aemeasurable hφ.aestronglyMeasurable]
  rfl

theorem Cloud.evolution_eq {A : Cloud ι d} (hs : Standard A.start) (hd : 2 ≤ d)
    (hh : h ∈ Ioc (0:ℝ) 1) :
    evolution A.start h h = A.combine (fun i => component A.start h (A.z i)) := by
  let U := physical A.start
  have : IsProbabilityMeasure (evolution A.start h h) := U.curve_prob (μ := A.start) h h
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro φ
  have hφ : Continuous (fun x => φ x) := φ.continuous
  have hc : HasCompactSupport (fun x => φ x) := φ.2
  obtain ⟨B,hb⟩ := hc.exists_bound_of_continuous hφ
  obtain ⟨C,hg⟩ := maxwell_control hd (prescribed_cont A.start)
    (fun _ ht => hs.prescribed_allowed hd ht) h hh.1.le
  have ht := hg.end_limit hs.toSecondMoments hh.1 hφ hb
  have hu := tendsto_finsetSum Finset.univ (fun i _ =>
    ((compatible hs hd i).test_component hh hφ hc).const_mul (A.p i))
  rw [A.integral_combination (fun _ => hφ.integrable_of_hasCompactSupport hc)]
  refine tendsto_nhds_unique ht (hu.congr' (Eventually.of_forall fun n => ?_))
  have hv (i : ι) := U.law_prob (μ := Measure.dirac (A.z i)) (mesh h n) (n+1)
  change _ = pairing (U.law A.start (mesh h n) (n+1)) _
  rw [show A.start = A.combine (fun i => Measure.dirac (A.z i)) from rfl,
    A.law_combination,pairing,A.integral_combination (fun _ => hφ.integrable_of_hasCompactSupport hc)]
  rfl

end
end Landau.Velocity.Atom
