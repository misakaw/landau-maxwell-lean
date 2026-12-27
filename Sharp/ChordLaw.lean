module
public import Sharp.ChordMargin
public import Sharp.ChordWalk
public import Sharp.TagHeat27
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Chord

variable [NeZero d] {M : ℝ → Space d} {c l : ℝ → ℝ} {A L R : ℝ} {i : Fin d}

theorem Band.discrete (hb : Band M c l t A L i R)
    {f : Space d → ℝ} {p : Space d → Space d} {K H : ℝ}
    (hr : Remainder f p K) (hK : 0 ≤ K) (hp : ∀ x i, |p x i| ≤ H)
    (z : Space d) {Y : ℝ}
    (hy : Tendsto (fun n => paths d (n+1) fun w =>
      cond M (mesh t n) z w (dualTest f p i)) refineNat (𝓝 Y)) :
    Y ≤ cap A L (R-A) := by
  let P n w := projection (cond M (mesh t n) z w) p
  have hm := hb.margin_limit (P := P) (fun n w j => projection_bound _ p hp j)
  have hl := ((((mesh_limit t).sqrt.const_sub 1).mul hm).add
    (loss_limit hb.dim hb.time K)).add (((mesh_limit t).sqrt.const_mul 2).mul_const H)
  simp only [Real.sqrt_zero,sub_zero,one_mul,add_zero,mul_zero,zero_mul] at hl
  apply le_of_tendsto_of_tendsto hy hl
  filter_upwards [(mesh_limit t).eventually_le_const zero_lt_one] with n hn
  have hh := mesh_pos hb.time n
  have hx (w : History d) (_hw : w.length = n+1) :=
    path_score hb.dim hh hn (fun s hs j => (hb.lower s hs).1.trans (hb.bottom s hs j))
      hb.bounded hb.bottom hb.top hb.minimum hb.width z w i hr hK hp
  have hw : (paths d (n+1) fun w => cond M (mesh t n) z w (dualTest f p i)) ≤
      paths d (n+1) fun w =>
        (1-Real.sqrt (mesh t n))*margin M c l A L (mesh t n) i w (P n w) +
        loss d (mesh t n) K (n+1) + 2*Real.sqrt (mesh t n)*H := by
    apply paths_mono
    intro w hw
    have hh' := hx w hw
    rw [hw] at hh'
    exact hh'
  simp only [Avg.add,Avg.const,Avg.mul] at hw
  exact hw

omit [NeZero d] in
theorem test_gradient_bound {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : ∃ H : ℝ, ∀ x j, |D j f x| ≤ H := by
  choose B hB using fun j => (hc.fderiv_apply ℝ (e j)).exists_bound_of_continuous
    (smooth_D j hf).continuous
  refine ⟨∑ j, |B j|,fun x j => ?_⟩
  have he : |D j f x| ≤ B j := by
    rw [← Real.norm_eq_abs]
    exact hB j x
  exact (he.trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun j => |B j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j))

theorem Band.weak (hb : Band M c l t A L i R)
    (hm : ∀ j, Continuous (fun s => M s j)) (z : Space d)
    {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ x, 2*D i f x - f x^2 ∂(maxwellSystem M hm).curve (Measure.dirac z) t t) ≤
      cap A L (R-A) := by
  obtain ⟨K,hK,hr⟩ := compact_remainder hf hc
  obtain ⟨H,hp⟩ := test_gradient_bound hf hc
  let g := dualTest f (fun x j => D j f x) i
  have hg : Continuous g := (continuous_const.mul (smooth_D i hf).continuous).sub
    (hf.continuous.pow 2)
  have hk : HasCompactSupport g := by
    have hD : HasCompactSupport (D i f) := hc.fderiv_apply ℝ (e i)
    have hs : HasCompactSupport (fun x => (f x)^2) := by
      simp only [sq]
      exact hc.mul_right
    exact (hD.mul_left (f := fun _ => 2)).sub hs
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous hg
  have hctl : (maxwellSystem M hm).Controlled := by
    exact tagResidual_controlled hb.dim hm
      (fun s hs j => (hb.lower s hs).1.trans (hb.bottom s hs j)) hb.bounded
  obtain ⟨_,hx⟩ := hctl t hb.time.le
  apply hb.discrete hr hK hp z
  refine (hx.end_limit (dirac_second z) hb.time hg hB).congr' ?_
  exact Eventually.of_forall fun n => (observation_eq M hm _ z _ hg hB).symm

#print axioms Band.weak

end Chord

end
end Landau.Sharp
