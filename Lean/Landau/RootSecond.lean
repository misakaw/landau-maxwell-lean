module

public import Landau.Root
public import Landau.PlaneParts

@[expose] public section

/-! L² derivatives of the square root, including the mixed and angular channels. -/

namespace Landau.Velocity
open MeasureTheory
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {d : ℕ} {u f g v w : Space d → ℝ}

def normSq (f : Space d → ℝ) := ∫ x, (f x)^2
def augment (f g : Space d → ℝ) := fun x => f x + (1/2)*g x

theorem augment_mem (hf : MemLp f 2 (law u)) (hg : MemLp g 2 (law u)) :
    MemLp (augment f g) 2 (law u) := hf.add (hg.const_mul (1/2))

theorem energy_augment (hf : MemLp f 2 (law u)) (hg : MemLp g 2 (law u)) :
    energy u (augment f g) = energy u f + bracket u f g + energy u g/4 := by
  apply (mean_energy (augment_mem hf hg)).eq
    (((mean_energy hf).add (mean_pair hf hg)).add ((mean_energy hg).div 4))
  intro x
  unfold augment
  ring

theorem bracket_augment (hf : MemLp f 2 (law u)) (hg : MemLp g 2 (law u))
    (hv : MemLp v 2 (law u)) (hw : MemLp w 2 (law u)) :
    bracket u (augment f g) (augment v w) =
      bracket u f v + (bracket u f w + bracket u v g)/2 + bracket u g w/4 := by
  apply (mean_pair (augment_mem hf hg) (augment_mem hv hw)).eq
    (((mean_pair hf hv).add (((mean_pair hf hw).add (mean_pair hv hg)).div 2)).add
    ((mean_pair hg hw).div 4))
  intro x
  unfold augment
  ring

theorem energy_add (hf : MemLp f 2 (law u)) (hg : MemLp g 2 (law u)) :
    energy u (fun x => f x + g x) = energy u f + energy u g + 2 * bracket u f g := by
  apply (mean_energy (f := fun x => f x + g x) (hf.add hg)).eq
    (((mean_energy hf).add (mean_energy hg)).add ((mean_pair hf hg).scale 2))
  intro x
  ring

namespace Direction
variable (X Y : Direction d)

theorem root_derivative (hu : ContDiff ℝ ∞ u) :
    X.act (root u) = fun x => (1/2)*root u x * X.act u x := by
  funext x
  cases X with
  | shift i => exact D_root hu i x
  | spin i j => exact rot_root hu i j x

theorem root_second (hu : ContDiff ℝ ∞ u) (x : Space d) :
    2*X.act (Y.act (root u)) x =
      root u x * augment (X.act (Y.act u)) (fun y => X.act u y * Y.act u y) x := by
  have hg := smooth_root hu
  have ht := Y.smooth hu
  have h₀ : X.act (fun _ => (1/2:ℝ)) x = 0 := by
    cases X with
    | shift i => exact D_const i x _
    | spin i j => simp [act,rot,D_const]
  rw [Y.root_derivative hu, X.product (contDiff_const.mul hg) ht, X.product contDiff_const hg,
      h₀,X.root_derivative hu]
  dsimp [augment]
  ring

theorem root_square (hu : ContDiff ℝ ∞ u) (x : Space d) :
    2*X.act (X.act (root u)) x =
      root u x * augment (X.act (X.act u)) (fun y => X.act u y ^ 2) x := by
  simp only [X.root_second X hu x, pow_two]

variable [IsProbabilityMeasure (law u)]

theorem square_norm (hu : ContDiff ℝ ∞ u)
    (hz : MemLp (X.act u) 2 (law u)) (hh : MemLp (X.act (X.act u)) 2 (law u)) :
    4 * normSq (X.act (X.act (root u))) =
      energy u (X.act (X.act u)) - energy u (fun x => X.act u x ^ 2)/12 := by
  have he := X.fourth_identity hu hz hh
  have h₀ : 3*bracket u (X.act (X.act u)) (fun x => X.act u x ^ 2) +
      energy u (fun x => X.act u x ^ 2) = 0 := by rw [energy_eq]; exact he
  unfold normSq
  rw [four_energy hu (X.root_square hu),energy_augment hh (X.square_memLp hu hz hh)]
  linarith only [h₀]

end Direction

namespace Regular
variable [IsProbabilityMeasure (law u)] (h : Regular u) (i j k : Fin d)
include h

theorem mem_DD_root : MemLp (D i (D j (root u))) 2 volume :=
  mem_by_root h.smooth (smooth_D i (smooth_D j (smooth_root h.smooth))).continuous
    (augment_mem (h.hess i j) (h.pp i j))
    ((Direction.shift i).root_second (.shift j) h.smooth)

theorem mem_Drot_root : MemLp (D k (rot i j (root u))) 2 volume :=
  mem_by_root h.smooth (smooth_D k (smooth_rot i j (smooth_root h.smooth))).continuous
    (augment_mem (h.grad i j k) (h.pF i j k))
    ((Direction.shift k).root_second (.spin i j) h.smooth)

theorem mem_rotrot_root : MemLp (rot i j (rot i j (root u))) 2 volume :=
  mem_by_root h.smooth (smooth_rot i j (smooth_rot i j (smooth_root h.smooth))).continuous
    (augment_mem (h.second i j i j) (h.F_sq i j))
    ((Direction.spin i j).root_square h.smooth)

theorem mixed_norm :
    4*normSq (D k (rot i j (root u))) =
      energy u (D k (rot i j u)) - bracket u (D k (D k u)) (fun x => (rot i j u x)^2)/2 -
      energy u (fun x => D k u x * rot i j u x)/4 := by
  have he : 4*normSq (D k (rot i j (root u))) =
      energy u (augment (D k (rot i j u)) (fun x => D k u x * rot i j u x)) :=
    four_energy h.smooth ((Direction.shift k).root_second (.spin i j) h.smooth)
  rw [he,energy_augment (h.grad i j k) (h.pF i j k)]
  linarith only [h.score_F i j k]

theorem hessian_cross :
    bracket u (augment (D i (D i u)) (fun x => (D i u x)^2))
      (augment (D j (D j u)) (fun x => (D j u x)^2)) =
      energy u (D i (D j u)) + bracket u (D i (D j u)) (fun x => D i u x * D j u x) +
      energy u (fun x => D i u x * D j u x)/4 := by
  rw [bracket_augment (h.hess i i) (h.p_sq i) (h.hess j j) (h.p_sq j)]
  have hp : bracket u (fun x => (D i u x)^2) (fun x => (D j u x)^2) =
      energy u (fun x => D i u x*D j u x) := by
    apply (mean_pair (h.p_sq i) (h.p_sq j)).eq (mean_energy (h.pp i j))
    intro x
    ring
  rw [hp]
  have hc := h.cross_score j i
  rw [show D j (D i u) = D i (D j u) from funext fun x => D_comm j i x h.smooth,
    show (fun x => D j u x * D i u x) = fun x => D i u x*D j u x from
      funext fun _ => mul_comm _ _] at hc
  linarith only [hc,h.cross_score i j,h.determinant i j]

end Regular
end
end Landau.Velocity
