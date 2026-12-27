module
public import Sharp.TagApprox
public import Sharp.TagBalance
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y V : Ω → Space d} {f u : Space d → ℝ} {M : Space d}
  {F : ℕ → Space d → ℝ} {U : Channel d → Ω → ℝ}

theorem TagApprox.pair (h : TagApprox F f) (hy : Measurable Y)
    (c : Channel d) (hc : MemLp (fun p => X c f (Y p)) 2 P)
    {g : Ω → ℝ} (hg : MemLp g 2 P) :
    Tendsto (fun n => ∫ p, X c (F n) (Y p)*g p ∂P) atTop
      (𝓝 (∫ p, X c f (Y p)*g p ∂P)) := by
  obtain ⟨B,hB⟩ := h.bound c
  have hd : Integrable (fun p => (B + |X c f (Y p)|) * |g p|) P :=
    ((memLp_const (μ := P) (p := 2) B).add hc.abs).integrable_mul hg.abs
  refine tendsto_integral_of_dominated_convergence _ ?_ hd ?_ ?_
  · intro n
    exact (((smooth_X c (h.smooth n)).continuous.measurable.comp hy).aestronglyMeasurable).mul
      hg.aestronglyMeasurable
  · intro n
    refine ae_of_all _ fun p => ?_
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (hB n (Y p)) (abs_nonneg _)
  · exact ae_of_all _ fun p => (h.limit c (Y p)).mul_const (g p)

theorem TagTest.limit (h : ∀ n, TagTest P Y V M U (F n)) (ha : TagApprox F f)
    (hy : Measurable Y) (hm : ∀ c, MemLp (fun p => X c f (Y p)) 2 P)
    (hu : ∀ c, MemLp (U c) 2 P) (hY : ∀ i, MemLp (fun p => Y p i) 2 P)
    (hv : ∀ i, MemLp (fun p => V p i) 2 P) : TagTest P Y V M U f := by
  have he : Tendsto (fun n => tagPairing P Y M U (F n)) atTop (𝓝 (tagPairing P Y M U f)) :=
    tendsto_finsetSum Finset.univ fun c _ =>
      (ha.pair hy c (hm c) (hu c)).const_mul (weights M (order d) c)
  have hh (W : Ω → Space d) (hw : ∀ i, MemLp (fun p => W p i) 2 P) :
      Tendsto (fun n => workPair P (F n) Y W) atTop (𝓝 (workPair P f Y W)) :=
    tendsto_finsetSum Finset.univ fun i _ => ha.pair hy (.inl i) (hm _) (hw i)
  exact tendsto_nhds_unique he (((hh Y hY).add (hh V hv)).congr fun n =>
    (show tagPairing P Y M U (F n) = _ from h n).symm)

theorem TagFields.log_test (hu : TagFields u) (hy : MeasurePreserving Y P (law u))
    (hv : ∀ i, MemLp (fun p => V p i) 2 P)
    (h : ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      TagTest P Y V M (tagScore Y u) φ) :
    TagTest P Y V M (tagScore Y u) u := by
  have hh := tag_range_approx hu.smooth
  have hY (i : Fin d) : MemLp (fun p => Y p i) 2 P :=
    (hu.second.velocity i).comp_measurePreserving hy
  have hX (c : Channel d) : MemLp (fun p => X c u (Y p)) 2 P :=
    (hu.field c).comp_measurePreserving hy
  refine TagTest.limit ?_ hh hy.measurable hX (hu.mem hy) hY hv
  intro n
  have ha := tag_clip_approx (hh.smooth n) (K := (n:ℝ)+1)
    (fun x => tagRange_bound n (u x))
  refine TagTest.limit (fun k => h _ (ha.smooth k) (clip_compact k _)) ha hy.measurable
    ?_ (hu.mem hy) hY hv
  intro c
  refine (hX c).abs.mono' (((smooth_X c (hh.smooth n)).continuous.measurable.comp
    hy.measurable).aestronglyMeasurable) ?_
  refine ae_of_all _ fun p => ?_
  rw [Real.norm_eq_abs,tagRange_X hu.smooth,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)

#print axioms TagFields.log_test

end
end Landau.Sharp
