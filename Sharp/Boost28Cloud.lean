module
public import Sharp.Boost28Final
public import Sharp.Boost28Upper
public import Sharp.Boost28Toll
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

namespace Prompt.Boost
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ : ℝ}

open Landau.Velocity.Walk
variable {ξ : Curve 3}

theorem cloud {ι : Type} [Fintype ι] {C : Cloud ι 3}
    (hv : MomentFlow ξ) (he : ξ 0 = C.start) (ht : 0 < t)
    (hm : MinDiffusion C.start (diffusivity C.start k))
    (hz : Zone (Axial.timeX t) (diffusivity C.start k))
    (hx : Axial.timeX t ≤ 1/16) (hd : diffusivity C.start k ≤ 9/10*Axial.timeX t)
    (hs : Digits.D3.Boost.Safe (Axial.timeX t) (diffusivity C.start k)) :
    ScaledD ξ t ≤ 4 := by
  have hn : Standard C.start := he ▸ hv.normal 0 le_rfl
  have hk (i : Fin 3) : Velocity.diagonal C.start i ≤ Velocity.diagonal C.start k := by
    have hh := hm.2.2 i
    unfold diffusivity at hh
    have hc' := (div_le_div_iff_of_pos_right (order_pos Early.h3)).mp hh
    linarith only [hc']
  have hq := upper hv he ht hk hm hz hx (fun _ hs _ _ hi hj he =>
    charge_bounds hn hs.1 hz.top hi hj he)
  have hl := amount_bound hn ht k (PH (Axial.timeX t) (diffusivity C.start k))
    (PC (Axial.timeX t) (diffusivity C.start k)) (weights_pos hz).1 (weights_pos hz).2
  have hh := Delta.scale_bound ht hz.pos (hq.trans (hl.trans (finish hz hx hd hs)))
  norm_num at hh
  exact hh

def boundary (t : ℝ) := 43/100*Axial.timeX t-11*(Axial.timeX t)^2

def inside (t δ : ℝ) : Prop :=
  Axial.timeX t < 1/39 ∧ (Axial.timeX t)^3 < δ ∧ δ < boundary t

theorem smaller (h : inside t δ) (ht : 0 < t) : Prompt.inside t δ := by
  have hh := h.2.2
  unfold boundary at hh
  refine ⟨by linarith only [h.1],h.2.1,?_⟩
  unfold Prompt.boundary
  linarith only [hh,Axial.timeX_pos ht]

theorem ceiling (t : ℝ) : boundary t ≤ 1849/440000 := by
  unfold boundary
  nlinarith only [sq_nonneg (2200*Axial.timeX t-43)]

theorem time_cut (t : ℝ) : 1/39 ≤ Axial.timeX t ↔ Real.log (39/38) ≤ t := by
  rw [Real.log_le_iff_le_exp (by norm_num),Axial.timeX,Real.exp_neg,le_sub_comm,
    inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  constructor <;> intro h <;> linarith only [h]

theorem frame (hv : MomentFlow ξ)
    (hk : MinDiffusion (ξ 0) (diffusivity (ξ 0) k)) (ht : 0 < t)
    (hs : ¬ inside t (diffusivity (ξ 0) k)) : ScaledD ξ t ≤ 4 := by
  by_cases hi : Prompt.inside t (diffusivity (ξ 0) k)
  · have hd := hi.2.2
    unfold Prompt.boundary at hd
    have hl : diffusivity (ξ 0) k ≤ 9/10*Axial.timeX t := by
      linarith only [hd,sq_nonneg (Axial.timeX t)]
    have hs' : Digits.D3.Boost.Safe (Axial.timeX t) (diffusivity (ξ 0) k) := by
      rcases le_or_gt (1/39) (Axial.timeX t) with h|h
      · exact Or.inl h
      exact Or.inr (le_of_not_gt fun hh => hs ⟨h,hi.2.1,hh⟩)
    by_contra! hb
    obtain ⟨E,_,_,_⟩ := universal_realization Early.h3
    obtain ⟨m,A,_,hA,hdiag,hbad⟩ :=
      atomic_violation_symmetric Early.h3 E hv ht (by norm_num) hb
    have hx (i : Fin 3) : diffusivity A.start i = diffusivity (ξ 0) i := by
      rw [diffusivity,hdiag]
      rfl
    have hy : MinDiffusion A.start (diffusivity A.start k) := by
      unfold MinDiffusion
      simp only [hx]
      exact hk
    have hz : Zone (Axial.timeX t) (diffusivity A.start k) :=
      ⟨Axial.timeX_pos ht,by linarith only [hi.1],hy.1,by
        rw [hx];linarith only [hl,hi.1]⟩
    obtain ⟨hξ,he⟩ := E.velocity_solution hA Early.h3
    exact hbad.not_ge (cloud hξ he ht hy hz hi.1.le
      (by rw [hx];exact hl) (by rw [hx];exact hs'))
  exact Prompt.frame hv hk ht (Prompt.escape.mp hi)

#print axioms cloud
#print axioms frame
#print axioms time_cut

end Prompt.Boost

end Dual

end
end Landau.Sharp
