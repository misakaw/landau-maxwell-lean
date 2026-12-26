module
public import Sharp.CovCostEdge
public import Sharp.CovCostBulk
public import Sharp.HeatLate
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000

open Landau.Dynamics Landau.Velocity.Walk


theorem cv_decay {m y A B : ℝ} (hm : 0 ≤ m) (hy : 0 ≤ y)
    (hh : y*(1+3*m) ≤ 1+m) (hb : B ∈ Icc (0:ℝ) 1)
    (ha : (1+m)^2*A ≤ (1+2*m)*(1+3*m)+B*(1+m)*(1-3*m)) :
    y*A - B*(y/(1+m))^2 ≤ 1+m/(1+m) := by
  have hn : 0 < 1+m := by positivity
  have h₁ : y*A - B*(y/(1+m))^2 ≤ y*(A-2*B/(1+m))+B := by
    have hid : y*(A-2*B/(1+m))+B - (y*A - B*(y/(1+m))^2) =
        B*(1-y/(1+m))^2 := by ring
    exact sub_nonneg.mp (hid.ge.trans' (mul_nonneg hb.1 (sq_nonneg _)))
  apply h₁.trans
  rcases le_total (A-2*B/(1+m)) 0 with h|h
  · linarith only [mul_nonpos_of_nonneg_of_nonpos hy h,hb.2,div_nonneg hm hn.le]
  have hx : y ≤ (1+m)/(1+3*m) := (le_div_iff₀ (by positivity)).mpr hh
  apply (add_le_add (mul_le_mul_of_nonneg_right hx h) (le_refl B)).trans
  field_simp
  linarith only [ha]

theorem cv_cost_rule {m y s δ z : ℝ} (hm : m ∈ Icc (0:ℝ) (1/6))
    (hs : s ∈ Icc (13/16:ℝ) 1) (hy : 0 ≤ y) (hh : y*(1+3*m) ≤ 1+m)
    (hcase : δ = 0 ∧ z = 25/36 ∨ δ = 1/6 ∧ z = 0) :
    y*((3+m/2)*cvDen s/cvNum m δ s - 5/2*s^2)
      - 5/2*s^2*(1-s)^2*z*(y/(1+m))^2 ≤ 1+m/(1+m) := by
  have he : (1+m)^2*(3+m/2)*cvDen s ≤
      ((1+2*m)*(1+3*m)+(5/2)*s^2*((1+m)^2+(1-s)^2*z*(1+m)*(1-3*m)))*
        cvNum m δ s := by
    rcases hcase with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact cv_cost_edge hm hs
    · exact cv_cost_bulk hm hs
  have hz : z ∈ Icc (0:ℝ) 1 := by
    rcases hcase with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num
  have hδ : 0 ≤ δ := by rcases hcase with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num
  have h₀ : 0 ≤ s := by linarith [hs.1]
  have hn := cv_num_pos hm hδ ⟨h₀,hs.2⟩
  apply cv_decay hm.1 hy hh
  · have hx := hz.1
    refine ⟨by positivity, ?_⟩
    have h₁ : s^2 ≤ 1 := by nlinarith [hs.2]
    have h₂ : (1-s)^2 ≤ 1/16 := by nlinarith [hs.1,hs.2]
    have ha := mul_le_mul h₁ h₂ (sq_nonneg _) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right ha hx,hz.2]
  field_simp
  linarith only [he]

end
end Landau.Sharp
