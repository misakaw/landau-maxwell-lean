module

public import Landau.LocalStrongLimit
public import Landau.AtomElliptic

@[expose] public section

/-! The actual scaled pieces converge strongly in L¹. In particular both
their second moments and an Lᵖ norm for some p > 1 are uniformly controlled. -/

namespace Landau.Velocity.Atom
open MeasureTheory Set Filter Topology Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h t : ℝ}

variable {ι : Type*} [Fintype ι]

open LocalLimit
variable {ν : Curve d}

def slice (ν : Curve d) (t : ℝ) := canonicalDensity (ν t)

theorem slice_meas (ν : Curve d) (t : ℝ) : Measurable (slice ν t) :=
  ((ν t).measurable_rnDeriv volume).ennreal_toReal

theorem slice_mass (hv : MomentFlow ν) (hS : StaticEstimate d) (ht : 0 < t) :
    (∫ x, slice ν t x) = 1 := by
  have _ := (hv.normal t ht.le).prob
  obtain ⟨hf,he⟩ := hv.canonical hS ht
  rw [slice,← hf.mass_eq,← he,mass]
  simp

theorem profile_approx (hv : MomentFlow ν) (hS : StaticEstimate d) (z : Space d) :
    ∃ C, ∀ᶠ t in 𝓝[>] (0:ℝ), Approximated (profile (ν 0) z t (slice ν t)) C := by
  obtain ⟨B,hb⟩ := profile_info hv hS
  refine ⟨1+B,?_⟩
  filter_upwards [hb,self_mem_nhdsWithin] with t hu ht
  have ht' : 0 < t := ht
  obtain ⟨hf,he⟩ := hv.canonical hS ht'
  refine ⟨fun n => profile (ν 0) z t (mix (ν t) (regR n) (regS n)),fun n =>
    profile_bv (hv.normal _ ht'.le) _ (rescaling_reg n).2.1 ht' (hu _ _ (rescaling_reg n)) z,?_⟩
  have hl := hf.gaussian_L1 (fun n => (rescaling_reg n).1)
    (fun n => (rescaling_reg n).2.1) tendsto_regR tendsto_regS
  refine hl.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [LocalLimit.gap,profile_distance _ _ ht']
  exact congrArg (fun m => ∫ x, |mix m (regR n) (regS n) x - slice ν t x|) he.symm

namespace Cloud
variable {A : Cloud ι d}

def uncut (A : Cloud ι d) (ν : Curve d) (i : ι) (t : ℝ) :=
  profile A.start (A.z i) t (slice ν t)
def restricted (A : Cloud ι d) (ν : Curve d) (i : ι) (t : ℝ) :=
  A.piece i t (slice ν t)

theorem agreement (A : Cloud ι d) (ν : Curve d) (i : ι) :
    AgreesLocally (𝓝[>] (0:ℝ)) (A.uncut ν i) (A.restricted ν i) := by
  intro B
  filter_upwards [A.exhaust i B] with t ht
  intro x hx
  exact (indicator_of_mem (ht hx) _).symm

theorem admissible (hv : MomentFlow ν) (hS : StaticEstimate d) (he : ν 0 = A.start)
    (i : ι) :
    ∃ C, ∀ᶠ t in 𝓝[>] (0:ℝ), Density (A.uncut ν i t) ∧ Measurable (A.uncut ν i t) ∧
      (∫ x, A.uncut ν i t x) ≤ 1 ∧ Approximated (A.uncut ν i t) C := by
  obtain ⟨C,hc⟩ := profile_approx hv hS (A.z i)
  rw [he] at hc
  refine ⟨C,?_⟩
  filter_upwards [hc,self_mem_nhdsWithin] with t h ht
  have ht' : 0 < t := ht
  refine ⟨profile_density _ _ ht' (hv.canonical hS ht').1,
    measurable_const.mul ((slice_meas _ t).comp (fromAtom_smooth _ _ _).continuous.measurable),?_,h⟩
  rw [uncut,profile_mass _ _ ht',slice_mass hv hS ht']

theorem strong [NeZero d] (hv : MomentFlow ν) (hS : StaticEstimate d) (he : ν 0 = A.start)
    (hm : ∀ t ∈ Ioc (0:ℝ) 1, ν t = A.combined t) (i : ι) :
    ∃ f p L M, Moment f M ∧ 1 < p ∧ PowerControl f p L ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ), Moment (A.restricted ν i t) M ∧ PowerControl (A.restricted ν i t) p L) ∧
      Tendsto (fun t => LocalLimit.gap (A.restricted ν i t) f) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) 1 ∧
      Density (slice ν t) ∧ densityMeasure (slice ν t) = A.combined t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    obtain ⟨hf,hf'⟩ := hv.canonical hS ht.1
    have hh : t ∈ Ioc (0:ℝ) 1 := ⟨ht.1,ht.2.le⟩
    exact ⟨hh,hf,hf'.symm.trans (hm t hh)⟩
  obtain ⟨M,hM⟩ := A.piece_moment i
  have hb : ∀ᶠ t in 𝓝[>] (0:ℝ), Moment (A.restricted ν i t) M ∧
      ∀ x, A.restricted ν i t x ≤ A.uncut ν i t x := by
    filter_upwards [hu] with t hh
    obtain ⟨hi,hb⟩ := hM t hh.1 _ hh.2.1 hh.2.2
    exact ⟨⟨A.piece_density i hh.1.1 hh.2.1,hi,hb⟩,A.piece_bound i hh.1.1 hh.2.1⟩
  have hw : TestLimits (𝓝[>] (0:ℝ)) (A.uncut ν i) :=
    fun _ hφ hc => ⟨_,A.profile_weak i (hu.mono (fun _ h => h.2)) hφ hc⟩
  obtain ⟨C,hc⟩ := admissible hv hS he i
  obtain ⟨f,p,L,hf,hp,hl,hL,ht⟩ := strong_limit hw hv.dim hc (A.agreement ν i) hb
  exact ⟨f,p,L,M,hf,hp,hl,(hb.and hL).mono (fun _ h => ⟨h.1.1,h.2⟩),ht⟩

end Cloud

end
end Landau.Velocity.Atom
