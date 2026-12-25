module
public import Sharp.RidgeStep
public import Sharp.TiltPhysical
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} {ν : Curve d} {t a b : ℝ}

variable {δ A B : ℝ}


theorem half_step (hv : MomentFlow ν) (hd : 3 ≤ d) (ht : 0 < t) (n : ℕ)
    (hr : Regular (flowLog ν (regR n) (regS n) t))
    {m : ℝ} (hm : m ∈ Icc (0:ℝ) (1/5)) (he : m = 1/order d)
    (hδ : MinDiffusion (ν 0) ((1+m)/2)) :
    sliceCost ν n t ≤ scale t*ridgeSource m (scale t)/(1+m) := by
  have hs : scale t ∈ Icc (0:ℝ) 1 := ⟨(scale_range ht).1.le,(scale_range ht).2.le⟩
  rcases le_total m (1/10) with hh|hh
  · have h : m ∈ Icc (0:ℝ) (1/10) := ⟨hm.1,hh⟩
    exact ridge_step hd hv ht n hr hm he (tilt_range h hs)
      (tilt_physical hv ht h he hδ n) (credit_certificate h hs)
  have h₀ := hs.1
  have h₁ := hm.1
  have hi : 0 ≤ 1-m := by linarith [hm.2]
  have ha : flatBand m (scale t) ∈ Ioc (0:ℝ) 1 := by
    unfold flatBand
    refine ⟨by positivity,?_⟩
    linarith only [mul_le_of_le_one_right hi hs.2]
  refine ridge_step hd hv ht n hr hm he ha ?_ (flat_certificate ⟨hh,hm.2⟩ hs)
  intro i
  have hh' := physical_axes hv hδ t ht n i
  rw [show flatBand m (scale t) * scale t =
      scale t * (scale t + (1+m)/2*Real.exp (-2*t)) by unfold flatBand scale; ring]
  exact hh'

theorem half_cap (hv : MomentFlow ν) (ht : 0 < t)
    (h : ∀ i, diagonal (ν 0) i ≤ (d:ℝ)/2) : ScaledD ν t ≤ (d:ℝ)+1 := by
  have hd := hv.dim
  have hp := order_pos hd
  let m := 1/order d
  have hm₀ : 0 ≤ m := by unfold m; positivity
  have hn : (d:ℝ)/order d=1+m := by unfold m; field_simp; unfold order; ring
  have hc : ∀ i, (1+m)/2 ≤ diffusivity (ν 0) i := by
    intro i
    rw [← hn,diffusivity,le_div_iff₀ hp,div_right_comm,div_mul_cancel₀ _ hp.ne']
    linarith only [h i]
  by_cases hi : 1/5 ≤ m
  · apply wide_cap hv ht
    intro i
    apply le_trans _ (hc i)
    unfold width
    split_ifs <;> linarith
  have hm : m ∈ Icc (0:ℝ) (1/5) := ⟨hm₀,(lt_of_not_ge hi).le⟩
  have hd' : 3 ≤ d := by
    by_contra! hh
    have he : d=2 := by omega
    have h' := hm.2
    norm_num [m,order,he] at h'
  have hm' := min_of_lower hv (by positivity) hc
  have he : m/(1+m) = 1/(d:ℝ) := by rw [← hn]; unfold m; field_simp
  have hw (x : ℝ) : ridgeA m*scale x + ridgeB m*scale x^2 + ridgeC m*scale x^3 =
      scale x * ridge m (scale x) := by unfold ridge; ring
  apply interval_curve (A := ridgeA m) (B := ridgeB m) (D := ridgeC m) hv ht
  · intro x hx _
    rw [hw]
    exact mul_nonneg (scale_range hx).1.le
      (ridge_pos hm ⟨(scale_range hx).1.le,(scale_range hx).2.le⟩)
  · intro x hx _ n hr
    apply (half_step hv hd' hx n hr hm rfl hm').trans
    rw [hw]
    have h' : scale x*ridgeSource m (scale x)/(1+m) =
        scale x*(2*ridgeA m+3*ridgeB m*scale x+4*ridgeC m*scale x^2) +
        m/(1+m)*(scale x*ridge m (scale x))^2 := by
      unfold ridgeSource
      field_simp
    rw [h',he,one_div,inv_mul_eq_div]
    exact le_of_eq (by ring)
  rw [hw]
  exact ridge_certificate hm ⟨(scale_range ht).1.le,(scale_range ht).2.le⟩

#print axioms half_cap

end
end Landau.Sharp
