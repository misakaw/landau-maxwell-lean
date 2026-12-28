module
public import Sharp.ThinCap28
public import Sharp.ThinOuter28
public import Sharp.TubeClass28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Thin

open Landau.Dynamics Landau.Velocity.Atom


variable {w : Space d} {P : Similarity d}

/-- Mean squared distance of the initial velocity from the line through a
unit vector w, written in the original coordinate system. -/
def transverse (μ : Measure (Space d)) (w : Space d) : ℝ :=
  ∫ v, r2 v - (vdot w v)^2 ∂μ

theorem transverse_eq (hn : Normalized μ) (w : Space d) :
    transverse μ w = (d:ℝ) - ∫ v, (vdot w v)^2 ∂μ := by
  have h : MemLp (fun v => vdot w v) 2 μ :=
    memLp_finsetSum Finset.univ (f := fun i (v : Space d) => w i * v i)
      (fun i _ => (hn.velocity i).const_mul _)
  rw [transverse,integral_sub hn.toSecondMoments.total.integrable h.integrable_sq,hn.energy]

theorem transverse_image (hn : Normalized μ)
    (hp : P.offset = 0) (hf : P.factor = 1) (i : Fin d) :
    ∃ w : Space d, r2 w = 1 ∧ transverse μ w = (d:ℝ) - diagonal (P.image 1 μ) i := by
  let w := P.L.symm (e i)
  have he : P.L w = e i := P.L.apply_symm_apply _
  have hdot (v : Space d) : vdot w v = P.act v i := by
    rw [Similarity.act,hp,add_zero,← vdot_basis_left (P.L v) i,← he,P.dot,hf,one_mul]
  have hw : r2 w = 1 := by
    have h := P.dot w w
    rw [he,vdot_self,vdot_self,hf,one_mul,basis_r2] at h
    exact h.symm
  refine ⟨w,hw,?_⟩
  rw [transverse_eq hn,Velocity.diagonal,rawMoment,P.image_integral zero_lt_one,one_mul]
  simp only [hdot,sq]

theorem axes (hd : 2 ≤ d) (hv : Weak ν) (hn : Normalized (ν 0)) :
    ∃ (ξ : Curve d) (i : Fin d) (w : Space d), MomentFlow ξ ∧
      MinDiffusion (ξ 0) (diffusivity (ξ 0) i) ∧ r2 w = 1 ∧
      transverse (ν 0) w = order d * diffusivity (ξ 0) i ∧
      ∀ t, 0 < t → ScaledD ξ t = ScaledD ν t := by
  obtain ⟨P,hp,hf,hs⟩ := hn.axes
  have hm := P.standard_path zero_lt_one hv hs
  obtain ⟨i,hi⟩ := Small.min_exists hm
  obtain ⟨w,hw,he⟩ := transverse_image hn hp hf i
  refine ⟨_,i,w,hm,hi,hw,?_,?_⟩
  · rw [he,P.path_zero,diffusivity,mul_div_cancel₀ _ (order_pos hd).ne']
  intro t ht
  rw [ScaledD,ScaledD,(hv.frame_at (static_estimate hd) hn hf ht).2]

#print axioms axes

end Thin

end
end Landau.Sharp
