module
public import Sharp.ObservationCross
public import Sharp.ObservationLaw
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open Landau.Dynamics
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {d : ℕ} {ν : Curve d} {r s a b t : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y Z : Ω → Space d}

variable {U : Channel d → Ω → ℝ} {V : Ω → Space d}

/-- The first order Stein identity follows from the defining
Gaussian tests. The weak scores need not be optimal. -/
theorem score_coordinate {μ : Measure (Space d)} (hμ : Standard μ)
    (hy : MeasurePreserving Y P μ) (hu : WeakScores P Y U) (i : Fin d) :
    (∫ ω, U (.inl i) ω * Y ω i ∂P) = 1 := by
  have := hμ.prob
  let c : Channel d := .inl i
  let r := regR 0
  let s := regS 0
  let u := logMix μ r s
  let Q := P.prod (normalNoise d s)
  have hs : 0 < s := (rescaling_reg 0).2.1
  have hr : 0 < r := (rescaling_reg 0).1
  have := normalNoise_prob d hs
  have := prob_logMix μ r hs
  have hg := gauss_density d hs
  have hn : Mean (normalNoise d s) 0 (fun z => z i) := by
    have ht := (mean_gauss_coord i hs).congr (g := fun z => gauss s z * z i)
      (fun _ => mul_comm _ _)
    exact ⟨hg.integrable_iff.mpr ht.integrable,
      (hg.integral_formula (fun z => z i)).trans ht.value⟩
  have h₁ : Mean P (∫ ω, U c ω ∂P) (U c) := ⟨(hu c).1.integrable (by norm_num),rfl⟩
  have h₂ : Mean P (∫ ω, U c ω * Y ω i ∂P) (fun ω => U c ω * Y ω i) :=
    ⟨(hu c).1.integrable_mul ((hμ.velocity i).comp_measurePreserving hy),rfl⟩
  have hp : MeasurePreserving Prod.fst Q P := measurePreserving_fst
  have hm : Mean Q (r*(∫ ω, U c ω * Y ω i ∂P))
      (fun z => U c z.1 * (z.2 + r • Y z.1) i) := by
    have h := (h₁.product hn).add ((h₂.preserving hp).scale r)
    rw [mul_zero,zero_add] at h
    refine h.congr fun z => ?_
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hA := weighted_observation (F := U c) (G := fun x => x i) hy.measurable r hs hm
  have hprep := hμ.prepared_mix r hs
  have hB := ((mean_pair (hprep.velocity i) (hprep.score i)).to_volume
    (smooth_logMix μ r hs).continuous).scale (-r)
  have he := hA.eq hB (by
    intro x
    have ha := ((channel_kernel μ c x r hs).preserving hy).value
    have hh : (∫ ω, kernel r s x (Y ω) * U c ω ∂P) =
        -r * (mix μ r s x * D i u x) := ((hu c).2 0 x).trans ha
    rw [hh,exp_logMix μ r hs]
    dsimp [u]
    ring)
  have hvp := hprep.vp i
  apply mul_left_cancel₀ hr.ne'
  change r*(∫ ω, U c ω*Y ω i ∂P) = r*1
  rw [he,show bracket (logMix μ r s) (fun x => x i) (D i (logMix μ r s)) = -1 by
    linarith only [hvp] ]
  ring

end
end Landau.Sharp
