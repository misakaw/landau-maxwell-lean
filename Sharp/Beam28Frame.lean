module
public import Sharp.CenterTransfer28
public import Sharp.Mask28Rank
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

open Landau.Velocity.Walk

variable {P : Similarity d} {w : Space d}

theorem image_line (hn : Normalized μ) (hp : P.offset = 0) (hf : P.factor = 1)
    (hs : Standard (P.image 1 μ)) (w : Space d) :
    Thin.transverse (P.image 1 μ) (P.L w) = Thin.transverse μ w := by
  have he (v : Space d) : vdot (P.L w) (P.act v) = vdot w v := by
    rw [Similarity.act,hp,add_zero,P.dot,hf,one_mul]
  rw [Thin.transverse_eq hs.normalized,Thin.transverse_eq hn,
    P.image_integral zero_lt_one,one_mul]
  simp only [he]

theorem line_frame (hv : Weak ν) (hn : Normalized (ν 0)) (hw : r2 w = 1) :
    ∃ (ξ : Curve d) (k : Fin d), MomentFlow ξ ∧ MinDiffusion (ξ 0) (diffusivity (ξ 0) k) ∧
      order d * diffusivity (ξ 0) k ≤ Thin.transverse (ν 0) w ∧
      ∀ t, 0 < t → ScaledD ξ t = ScaledD ν t := by
  obtain ⟨Q,h₀,h₁,hs⟩ := hn.axes
  have hm := Q.standard_path zero_lt_one hv hs
  obtain ⟨k,hk⟩ := Small.min_exists hm
  refine ⟨_,k,hm,hk,?_,?_⟩
  · have he : r2 (Q.L w) = 1 := by rw [← vdot_self,Q.dot,h₁,one_mul,vdot_self,hw]
    have hh := Center.away hv.dim (hm.normal 0 le_rfl) hk.2.2 (Q.L w) he
    rw [Q.path_zero,image_line hn h₀ h₁ hs] at hh
    rw [Q.path_zero]
    exact hh
  intro t ht
  rw [ScaledD,ScaledD,(hv.frame_at (static_estimate hv.dim) hn h₁ ht).2]

theorem axial_of_line (hv : Weak ν) (hn : Normalized (ν 0)) (hw : r2 w = 1)
    (hz : Thin.transverse (ν 0) w = 0) :
    ∃ (ξ : Curve d) (k : Fin d), MomentFlow ξ ∧ AxialData (ξ 0) k ∧
      ∀ t, 0 < t → ScaledD ξ t = ScaledD ν t := by
  obtain ⟨ξ,k,hm,_,hb,he⟩ := line_frame hv hn hw
  rw [hz,diffusivity,mul_div_cancel₀ _ (order_pos hv.dim).ne'] at hb
  exact ⟨ξ,k,hm,le_antisymm ((hm.normal 0 le_rfl).second_bound k) (sub_nonpos.mp hb),he⟩

#print axioms line_frame
#print axioms axial_of_line

end Dual

end
end Landau.Sharp
