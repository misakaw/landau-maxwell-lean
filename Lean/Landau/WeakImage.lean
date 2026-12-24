module

public import Landau.ImageMeasure
public import Landau.ClockChange
public import Landau.Conservation

@[expose] public section

/-! The weak equation after mass and velocity normalization. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

variable {d : ℕ} (P : Similarity d) {k : ℝ} {μ : Curve d}

theorem TimeEquation.congr_on {F G F' G' : ℝ → ℝ} (h : TimeEquation F G)
    (hF : ∀ t, 0 ≤ t → F t = F' t) (hG : ∀ t, 0 ≤ t → G t = G' t) :
    TimeEquation F' G' := by
  intro η hη
  have he : weakIntegrand F G η =ᵐ[volume.restrict (Ici (0:ℝ))] weakIntegrand F' G' η := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [weakIntegrand,weakIntegrand,hF t ht,hG t ht]
  exact ⟨(h η hη).integrable.congr he,(integral_congr_ae he.symm).trans (h η hη).value⟩

def Similarity.path (k : ℝ) (μ : Curve d) : Curve d := fun t => P.image k (μ (k*t))

theorem Weak.image_path (h : Weak μ) (hk : 0 < k) : Weak (P.path k μ) where
  dim := h.dim
  finite t ht := by
    let _ := h.finite (k*t) (mul_nonneg hk.le ht)
    exact P.image_finite k _
  second t ht := by
    let _ := h.finite (k*t) (mul_nonneg hk.le ht)
    exact P.image_second k (h.second (k*t) (mul_nonneg hk.le ht))
  bounded b hb := by
    obtain ⟨U,hU⟩ := h.bounded _ (mul_nonneg hk.le hb)
    obtain ⟨V,hV⟩ := Conservation.mass_bounded h (mul_nonneg hk.le hb)
    refine ⟨k * (2 * (P.factor * U + r2 P.offset * V)),?_⟩
    intro t ht
    have hs : k*t ∈ Icc 0 (k*b) :=
      ⟨mul_nonneg hk.le ht.1,mul_le_mul_of_nonneg_left ht.2 hk.le⟩
    let _ := h.finite (k*t) hs.1
    refine (P.image_moment_bound hk (h.second (k*t) hs.1)).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (hU _ hs) P.pos.le)
        (mul_le_mul_of_nonneg_left (hV _ hs) (r2_nonneg _))) (by norm_num)) hk.le
  cont φ hc hkφ := by
    have hl := h.cont _ (hc.comp P.continuous) (P.compact hkφ)
    have hf : Continuous (fun t : ℝ => k*t) := continuous_const.mul continuous_id
    simp_rw [Similarity.path,P.image_pairing hk]
    exact continuousOn_const.mul (hl.comp hf.continuousOn (fun _ ht => mul_nonneg hk.le ht))
  absolute φ hφ hc t ht := by
    have hs := mul_nonneg hk.le ht
    let _ := h.finite (k*t) hs
    exact P.image_absolute k hφ (h.absolute _ (hφ.comp P.smooth) (P.compact hc) _ hs)
  equation φ hφ hc := by
    have he := (h.equation _ (hφ.comp P.smooth) (P.compact hc)).dilate hk
    refine he.congr_on (fun t _ => (P.image_pairing hk _ φ).symm) ?_
    intro t ht
    let _ := h.finite (k*t) (mul_nonneg hk.le ht)
    exact (P.image_collision hk _ hφ).symm

end
end Landau.Velocity
