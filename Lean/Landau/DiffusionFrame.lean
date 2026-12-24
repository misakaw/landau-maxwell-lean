module

public import Landau.ProfileEntropy

@[expose] public section

/-! Return the diffusion asymptotics to the original coordinate frame.
The orthogonal frame and the continuous probability space in the final
result are both existentially quantified. -/

namespace Landau.Velocity.Atom
open MeasureTheory Set Filter Topology Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h t : ℝ}

variable {ι : Type*} [Fintype ι]


open ProbabilityTheory

variable [NeZero d] {E : Experiment d} {A : Cloud ι d}
  {P : Similarity d} {ν : Curve d}

/-- Complete diffusion description in principal coordinates. -/
structure DiffusionLimit (E : Experiment d) (A : Cloud ι d) : Prop extends Scaling E A where
  processes : Cloud.JointScaling E A
  conditional_limit : ∀ i, TendstoInDistribution (Cloud.centered E A i) (𝓝[>] (0:ℝ))
    (E.path (localModel A.start (A.z i) 0) 1) (fun _ => Cloud.atAtom E A i) E.P
  profiles : ∀ i, Cloud.ProfileLimit E A i
  entropy : Tendsto
    (fun t => entropyAt (E.pathLaw A.start) t + A.exponent/2 * Real.log t)
    (𝓝[>] (0:ℝ)) (𝓝 (Cloud.entropyConstant E A))
  production : Tendsto (fun t => t * dissipationAt (E.pathLaw A.start) t)
    (𝓝[>] (0:ℝ)) (𝓝 (A.exponent/2))

theorem Cloud.diffusion_limit (hc : E.ContinuousPaths)
    (hb : StandardDrivers E.P E.information E.brown) (hi : HasIsometry E)
    (hs : Standard A.start) (hd : 2 ≤ d) : DiffusionLimit E A := by
  have hz := Cloud.scaling hc hb hs hd
  have hp : JointScaling E A := fun _ hh => scaled_path_law hc hb hi hs hd hh
  exact ⟨hz,hp,hp.weak_limit,hp.profile_limit hz.physical,hp.entropy_limit hz.physical,
    hp.production_limit hz.physical⟩

/-- A solution and the same entropy constant in the original frame. -/
structure DiffusionFrame (E : Experiment d) (A : Cloud ι d) (ν : Curve d) (P : Similarity d) :
    Prop where
  offset : P.offset = 0
  scale : P.factor = 1
  principal : Standard (A.moved P).start
  representation : DiffusionLimit E (A.moved P)
  marginal : EqOn (P.path 1 ν) (E.pathLaw (A.moved P).start) (Ici 0)
  entropy : Tendsto
    (fun h => entropyAt ν h - A.exponent/2 * Real.log (1/h)) (𝓝[>] (0:ℝ))
    (𝓝 (Cloud.entropyConstant E (A.moved P)))
  production : Tendsto (fun h => h * dissipationAt ν h)
    (𝓝[>] (0:ℝ)) (𝓝 (A.exponent/2))

theorem Cloud.in_frame (hv : Weak ν) (h₀ : ν 0 = A.start) (hs : Normalized A.start)
    (hoff : P.offset = 0) (hp : P.factor = 1) (hs' : Standard (A.moved P).start)
    (hr : DiffusionLimit E (A.moved P)) : DiffusionFrame E A ν P := by
  have hx : P.path 1 ν 0 = (A.moved P).start := by
    rw [P.path_zero,h₀,A.start_moved]
  have hm := (hr.physical.unique _ (hv.image_path P zero_lt_one) hx).symm
  have hS : StaticEstimate d := static_estimate hv.dim
  have h₁ := hr.entropy
  have h₂ := hr.production
  rw [A.exponent_moved] at h₁ h₂
  refine ⟨hoff,hp,hs',hr,hm,h₁.congr' ?_,h₂.congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have htp : 0 < t := ht
    have he : entropyAt (E.pathLaw (A.moved P).start) t = entropyAt ν t := by
      rw [← (hv.frame_at hS (h₀.symm ▸ hs) hp htp).1]
      exact congrArg (fun m => ∫ x, entropyIntegrand (canonicalDensity m) x) (hm htp.le).symm
    rw [he,one_div,Real.log_inv,mul_neg,sub_neg_eq_add]
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have htp : 0 < t := ht
    rw [← (hv.frame_at hS (h₀.symm ▸ hs) hp htp).2,dissipationAt,dissipationAt,hm htp.le]

theorem DiffusionFrame.limits (h : DiffusionFrame E A ν P) : AtomicLimits ν A :=
  ⟨⟨_,h.entropy⟩,h.production⟩


end
end Landau.Velocity.Atom
