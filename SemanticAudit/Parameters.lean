module

public import SemanticAudit.LinearTests

@[expose] public section

/-! Continuity of Gaussian averages as the mixing law, centre and variance vary. -/

namespace Landau.Velocity.ArticleFlow
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {d : ℕ} {ν : Curve d} {M : ℝ → Fin d → ℝ}
  {μ : Measure (Space d)} {φ : Space d → ℝ} {x : Space d} {r s t b C : ℝ}


/-- Changing both the centre and the scale, uniformly for laws of bounded energy. -/
theorem average_bound [IsProbabilityMeasure μ] (hm : SecondMoments μ)
    (hb : (∫ y, r2 y ∂μ) ≤ b) (hf : GaussTerm φ)
    (hc : 0 ≤ C) (hC : ∀ z, ‖fderiv ℝ φ z‖ ≤ C)
    (x z : Space d) (r k : ℝ) :
    dist (average μ r φ x) (average μ k φ z) ≤
      C * (dist x z + dist r k * (1 + b)) := by
  have hW : Mean μ (1 + ∫ y, r2 y ∂μ) Walk.weight :=
    (Mean.const 1).add ⟨hm.total.integrable, rfl⟩
  have hj := ((Mean.const (μ := μ) (dist x z)).add (hW.scale (dist r k))).scale C
  unfold average
  rw [dist_eq_norm, ← integral_sub (hf.affine_integrable μ x r) (hf.affine_integrable μ z k)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) dist_nonneg)) hc)
  rw [← hj.value]
  apply norm_integral_le_of_norm_le hj.integrable
  refine ae_of_all _ fun y => ?_
  have he := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun v _ => hf.smooth.differentiable (by simp) v)
    (fun v _ => hC v) (convex_univ : Convex ℝ (Set.univ : Set (Space d)))
    (mem_univ (z-k • y)) (mem_univ (x-r • y))
  refine he.trans (mul_le_mul_of_nonneg_left ?_ hc)
  rw [show x - r • y - (z - k • y) = (x-z) - (r-k) • y by rw [sub_smul]; abel,
    dist_eq_norm, dist_eq_norm]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Walk.norm_weight _) (norm_nonneg _))

variable {ι : Type*} {l : Filter ι} {u a : ι → ℝ} {z : ι → Space d}

theorem average_converges (h : LinearLaw M ν) (hf : GaussTerm φ)
    (ht : 0 ≤ t) (hu : Tendsto u l (𝓝 t)) (hu₀ : ∀ᶠ i in l, 0 ≤ u i)
    (ha : Tendsto a l (𝓝 r)) (hz : Tendsto z l (𝓝 x)) :
    Tendsto (fun i => average (ν (u i)) (a i) φ (z i)) l (𝓝 (average (ν t) r φ x)) := by
  obtain ⟨C,hc,hC⟩ := hf.fderiv_bound
  obtain ⟨B,_,hB⟩ := hf.bounded
  obtain ⟨L,hL⟩ := h.bounded (t+1) (ht.trans (lt_add_one t).le)
  have hφ : Continuous (fun y => φ (x-r • y)) := hf.smooth.continuous.comp (by fun_prop)
  have ho : Tendsto (fun i => average (ν (u i)) r φ x) l (𝓝 (average (ν t) r φ x)) :=
    ((bounded_cont h (C := B) hφ (fun _ => hB _) t ht).tendsto).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hu, hu₀⟩)
  apply ho.congr_dist
  have h0 : Tendsto (fun i => C * (dist x (z i) + dist r (a i) * (1+L))) l (𝓝 0) := by
    simpa only [dist_self, zero_mul, add_zero, mul_zero] using
      (((tendsto_const_nhds (x := x)).dist hz).add
        (((tendsto_const_nhds (x := r)).dist ha).mul_const (1+L))).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h0
  filter_upwards [hu₀, hu.eventually (gt_mem_nhds (lt_add_one t))] with i hi hi'
  let _ := h.prob _ hi
  exact average_bound (h.second _ hi) (hL _ ⟨hi, le_of_lt hi'⟩) hf hc hC _ _ _ _

/-- Differentiating the translated Gaussian written at unit variance. -/
def scaledAverage (μ : Measure (Space d)) (r b : ℝ) (φ : Space d → ℝ) (x : Space d) :=
  average μ (b*r) φ (b • x)

theorem scaled_D [IsFiniteMeasure μ] (hf : GaussTerm φ) (i : Fin d) (r b : ℝ) (x : Space d) :
    D i (scaledAverage μ r b φ) x = b * scaledAverage μ r b (D i φ) x := by
  have hd := D_affine i 0 x b (hf.smooth_average (b*r) μ)
  simp only [zero_add, hf.D_average i (b*r) μ] at hd
  exact hd

theorem scaled_joint (h : LinearLaw M ν) (r : ℝ)
    {a : ℝ → ℝ} (ha : ContinuousOn a (Ici 0)) (hf : GaussTerm φ) :
    Joint (Ici 0) (fun t => scaledAverage (ν t) r (a t) φ) := by
  intro n
  induction n generalizing φ with
  | zero =>
    refine ⟨fun t ht => ?_, ?_⟩
    · let _ := h.prob t ht
      exact (hf.smooth_average _ _).comp (show ContDiff ℝ ∞ (fun x : Space d => a t • x) by fun_prop)
    · intro p hp
      have hu : Tendsto (fun z : Phase d => z.1) (𝓝[Ici 0 ×ˢ univ] p) (𝓝 p.1) :=
        continuous_fst.continuousWithinAt
      have hr : ∀ᶠ z : Phase d in 𝓝[Ici 0 ×ˢ univ] p, 0 ≤ z.1 :=
        by filter_upwards [self_mem_nhdsWithin] with z hz; exact hz.1
      have ha' := (ha p.1 hp.1).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hu,hr⟩)
      exact average_converges h hf hp.1 hu hr (ha'.mul_const r)
        (ha'.smul continuous_snd.continuousWithinAt)
  | succ n ih =>
    refine ⟨ih hf, fun i => ((Jet.time n ha).mul (ih (hf.partialD i))).congr ?_⟩
    intro t ht x
    let _ := h.prob t ht
    exact (scaled_D hf i r (a t) x).symm

theorem rewrite_mix (μ : Measure (Space d)) (r : ℝ) (hs : 0 < s) :
    mix μ r s = fun x => (Real.sqrt s ^ d)⁻¹ *
      scaledAverage μ r (Real.sqrt s)⁻¹ (gauss 1) x := by
  funext x
  unfold mix scaledAverage average
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [mul_smul, ← smul_sub, ← gauss_dilate hs,
    smul_inv_smul₀ (Real.sqrt_pos.mpr hs).ne']
  rfl

theorem variable_joint {v : ℝ → ℝ} (h : LinearLaw M ν) (r : ℝ)
    (hc : ContinuousOn v (Ici 0)) (hv : ∀ t, 0 ≤ t → 0 < v t) :
    Joint (Ici 0) (fun t => mix (ν t) r (v t)) := by
  have hs := hc.sqrt
  have hp := fun t (ht : t ∈ Ici (0:ℝ)) => (Real.sqrt_pos.mpr (hv t ht)).ne'
  have hu := scaled_joint h r (hs.inv₀ hp) (GaussTerm.normal zero_lt_one)
  have hj := (Joint.time ((hs.pow d).inv₀ (fun t ht => pow_ne_zero _ (hp _ ht)))).mul hu
  exact fun n => (hj n).congr fun t ht x => (congrFun (rewrite_mix (ν t) r (hv _ ht)) x).symm

theorem scaled_smooth [IsFiniteMeasure μ] (hf : GaussTerm φ) (r b : ℝ) :
    ContDiff ℝ ∞ (scaledAverage μ r b φ) :=
  (hf.smooth_average (b*r) μ).comp (show ContDiff ℝ ∞ (fun x : Space d => b • x) by fun_prop)

theorem scaled_D_mul [IsFiniteMeasure μ] (hf : GaussTerm φ) (i : Fin d) (r b A : ℝ) :
    D i (fun x => A * scaledAverage μ r b φ x) =
      fun x => A * b * scaledAverage μ r b (D i φ) x := by
  funext x
  rw [D_mul i x contDiff_const (scaled_smooth hf r b), D_const, scaled_D hf i]
  ring

theorem rewrite_second (μ : Measure (Space d)) [IsFiniteMeasure μ] (r : ℝ)
    (hs : 0 < s) (i : Fin d) :
    D i (D i (mix μ r s)) = fun x =>
      (Real.sqrt s ^ d)⁻¹ * (Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹ *
        scaledAverage μ r (Real.sqrt s)⁻¹ (D i (D i (gauss 1))) x := by
  rw [rewrite_mix μ r hs, scaled_D_mul (GaussTerm.normal zero_lt_one),
    scaled_D_mul ((GaussTerm.normal zero_lt_one).partialD _)]

theorem second_converges (h : LinearLaw M ν) (i : Fin d) (r : ℝ) (x : Space d)
    (ht : 0 ≤ t) (hu : Tendsto u l (𝓝 t)) (hu₀ : ∀ᶠ j in l, 0 ≤ u j)
    (hs : 0 < s) (ha : Tendsto a l (𝓝 s)) :
    Tendsto (fun j => D i (D i (mix (ν (u j)) r (a j))) x) l
      (𝓝 (D i (D i (mix (ν t) r s)) x)) := by
  let _ := h.prob t ht
  rw [rewrite_second _ _ hs]
  have hp := (Real.sqrt_pos.mpr hs).ne'
  have hl := ha.sqrt.inv₀ hp
  have hi := average_converges h
    (((GaussTerm.normal zero_lt_one).partialD i).partialD i) ht hu hu₀ (hl.mul_const r)
      (hl.smul (tendsto_const_nhds (x := x)))
  have hk := (((ha.sqrt.pow d).inv₀ (pow_ne_zero _ hp)).mul hl).mul hl
  apply (hk.mul hi).congr'
  filter_upwards [hu₀, ha.eventually (lt_mem_nhds hs)] with j hj hj'
  let _ := h.prob _ hj
  exact (congrFun (rewrite_second (ν (u j)) r hj' i) x).symm

end
end Landau.Velocity.ArticleFlow
