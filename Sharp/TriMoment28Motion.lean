module
public import Sharp.TriMoment28Grid
public import Sharp.TriMoment28Flow
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

namespace Rotation

open Arc (Speed)
variable {x z : ℝ} {Q H E : ℝ → ℝ}

structure Changes (x z : ℝ) (B : ℝ → Coeff) (D : Coeff) : Prop where
  d₁ : Speed x z (fun r => (B r).d₁) D.d₁
  d₂ : Speed x z (fun r => (B r).d₂) D.d₂
  d₃ : Speed x z (fun r => (B r).d₃) D.d₃
  d₄ : Speed x z (fun r => (B r).d₄) D.d₄
  jump : Speed x z (fun r => (B r).jump) D.jump
  turn₁ : Speed x z (fun r => (B r).turn₁) D.turn₁
  turn₂ : Speed x z (fun r => (B r).turn₂) D.turn₂
  turn₃ : Speed x z (fun r => (B r).turn₃) D.turn₃
  source : Speed x z (fun r => (B r).source) D.source

theorem changes (hq : Speed x z Q (-Q x*(1-Q x)))
    (hh : Speed x z H (Q x*(1-H x)*H x))
    (he : Speed x z E (speed (Q x) (H x)*E x)) (hl : H x ≤ 1) :
    Changes x z (fun r => main (Q r) (H r) (E r)) (dot (Q x) (H x) (E x)) := by
  have hr := speed_rho hh
  have hr₂ := hr.pow 2
  have hr₃ := hr.pow 3
  have hr₄ := hr.pow 4
  have hm : (fun r => main (Q r) (H r) (E r)) = fun r =>
      (⟨rho (H r),rho (H r)^2,rho (H r)^3,rho (H r)^4,
        rho (H r)^2*(1-rho (H r)^2),E r*rho (H r),E r*rho (H r)^2,E r*rho (H r)^3,
        Q r^12*rho (H r)^2*(1-rho (H r)^4)/2⟩ : Coeff) :=
    funext (fun _ => main_eq _ _ _)
  rw [hm,dot_eq _ _ _ hl]
  refine ⟨hr,hr₂.change ?_,hr₃.change ?_,hr₄.change ?_,
    (hr₂.mul ((Speed.const 1).sub hr₂)).change ?_,(he.mul hr).change ?_,
    (he.mul hr₂).change ?_,(he.mul hr₃).change ?_,
    ((((hq.pow 12).mul hr₂).mul ((Speed.const 1).sub hr₄)).div_const 2).change ?_⟩ <;>
    norm_num <;> ring

end Rotation

#print axioms Rotation.changes

end
end Landau.Sharp.TriMoment
