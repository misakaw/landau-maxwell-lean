module

public import Landau.SmoothContinuity

@[expose] public section

/-! The functions of the integration variable obtained by translating a Gaussian. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {d : ℕ} {s r : ℝ} {x : Space d} {f g : Space d → ℝ}

def Translated (x : Space d) (r : ℝ) (f : Space d → ℝ) : Prop :=
  r ≠ 0 ∧ ∃ p, GaussTerm p ∧ f = (fun y => p (x-r • y))

namespace Translated

theorem kernel_test (x : Space d) (hr : 0 < r) (hs : 0 < s) : Translated x r (kernel r s x) :=
  ⟨hr.ne',gauss s,GaussTerm.normal hs,rfl⟩

variable (h : Translated x r f)
include h

theorem smooth : ContDiff ℝ ∞ f := by
  obtain ⟨_,p,hp,rfl⟩ := h
  exact hp.smooth.comp (show ContDiff ℝ ∞ (fun y => x-r • y) by fun_prop)

theorem bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖f y‖ ≤ C := by
  obtain ⟨_,p,hp,rfl⟩ := h
  obtain ⟨C,hC,hb⟩ := hp.bounded
  exact ⟨C,hC,fun _ => hb _⟩

theorem integrable (μ : Measure (Space d)) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨_,p,hp,rfl⟩ := h
  exact hp.affine_integrable μ x r

theorem plus (hg : Translated x r g) : Translated x r (fun y => f y + g y) := by
  obtain ⟨hr,p,hp,rfl⟩ := h
  obtain ⟨_,q,hq,rfl⟩ := hg
  exact ⟨hr,_,hp.plus hq,rfl⟩

theorem minus (hg : Translated x r g) : Translated x r (fun y => f y - g y) := by
  obtain ⟨hr,p,hp,rfl⟩ := h
  obtain ⟨_,q,hq,rfl⟩ := hg
  exact ⟨hr,_,hp.minus hq,rfl⟩

theorem scale (c : ℝ) : Translated x r (fun y => c * f y) := by
  obtain ⟨hr,p,hp,rfl⟩ := h
  exact ⟨hr,_,hp.scale c,rfl⟩

theorem coord (i : Fin d) : Translated x r (fun y => y i * f y) := by
  obtain ⟨hr,p,hp,rfl⟩ := h
  refine ⟨hr,_,((hp.scale (x i)).minus (hp.coord i)).scale r⁻¹,?_⟩
  funext y
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

theorem partialD (i : Fin d) : Translated x r (D i f) := by
  obtain ⟨hr,p,hp,rfl⟩ := h
  refine ⟨hr,_,(hp.partialD i).scale (-r),?_⟩
  funext y
  have he : (fun y => p (x-r • y)) = fun y => p (x+(-r) • y) :=
    funext fun _ => by rw [neg_smul,sub_eq_add_neg]
  rw [he,D_affine _ _ _ _ hp.smooth,neg_smul,sub_eq_add_neg]

theorem spin (i j : Fin d) : Translated x r (rot i j f) :=
  ((h.partialD j).coord i).minus ((h.partialD i).coord j)

theorem at_weak {ν : Curve d} (hw : NormalizedWeak ν) :
    ContinuousOn (fun t => pairing (ν t) f) (Ici 0) := by
  obtain ⟨_,_,hb⟩ := h.bounded
  exact hw.bounded_continuous h.smooth.continuous hb

end Translated

theorem Standard.sum_diffusivity {μ : Measure (Space d)} (h : Standard μ) (hd : 2 ≤ d) :
    ∑ i, diffusivity μ i = (d:ℝ) := by
  have hq : 0 < (d:ℝ)-1 := order_pos hd
  simp only [diffusivity,order,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_sub_distrib,h.trace,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem Standard.diffusivity_nonneg {μ : Measure (Space d)} (h : Standard μ) (hd : 2 ≤ d)
    (i : Fin d) : 0 ≤ diffusivity μ i :=
  div_nonneg (sub_nonneg.mpr (h.second_bound i)) (order_pos hd).le

end
end Landau.Velocity
