module
public import Sharp.Sway29Fourth
public import Sharp.Sway29Noise
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Sway
open Flex AngleMix
variable {d : ℕ}
variable {n : ℕ} {w : Fin n → ℝ}

variable {C : Fin n → (Mat d)} {Y : Fin n → Space d} {c : ℝ} {j : Fin d}
    {H : Fin n → ℝ} {z : Space d → ℝ}

def observed (w : Fin n → ℝ) (C : Fin n → (Mat d)) (Y : Fin n → Space d) :=
  densityMeasure (law w C Y)

def mark (w : Fin n → ℝ) (C : Fin n → (Mat d)) (Y : Fin n → Space d) (H : Fin n → ℝ) :=
  posterior w (kernel C Y) fun i _ => H i

def joint (w : Fin n → ℝ) (C : Fin n → (Mat d)) (Y : Fin n → Space d)
    (H : Fin n → ℝ) (z : Space d → ℝ) :=
  ∫ X, mark w C Y H X * z X ∂observed w C Y

theorem Proper.dens (h : Proper w C) (Y : Fin n → Space d) :
    Density (law w C Y) := ⟨h.integrable Y,fun _ => (h.pos Y _).le⟩

theorem Proper.joint_eq (h : Proper w C) (Y : Fin n → Space d) (H : Fin n → ℝ)
    (z : Space d → ℝ) :
    joint w C Y H z = ∫ X, numerator w (kernel C Y) (fun i x => H i*z x) X := by
  rw [joint,observed,(h.dens Y).integral_formula]
  apply integral_congr_ae
  filter_upwards with X
  rw [← mul_assoc]
  have he : law w C Y X * mark w C Y H X = numerator w (kernel C Y) (fun i _ => H i) X :=
    reconstruct_numerator _ _ _ X (h.pos Y X).ne'
  rw [he,numerator,numerator,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Proper.action_joint (h : Proper w C) (Y : Fin n → Space d)
    (H : Fin n → ℝ) (j : Fin d) :
    action w C Y (aim j H) = joint w C Y H (axialScore w C Y j) := by
  rw [action,h.joint_eq]
  simp only [firstTermD,coord,axialScore]

theorem Proper.mark_limit (h : Proper w C) (Y : Fin n → Space d) (H : Fin n → ℝ) :
    MemLp (mark w C Y H) 2 (observed w C Y) ∧
    (∫ X, (mark w C Y H X)^2 ∂observed w C Y) ≤ ∑ i, w i*(H i)^2 := by
  have ht := h.regular Y
  have hs : Continuous (mark w C Y H) :=
    (Bayes.post_smooth ht.pos ht.smooth
      (T:=fun i _ => H i) (fun _ => contDiff_const)).continuous
  have hh (i) : Mean volume ((H i)^2) (fun X => kernel C Y i X*(H i)^2) := by
    have hi : Mean volume 1 (kernel C Y i) :=
      ⟨normal_integrable (h.spd i) _,normal_integral (h.spd i) _⟩
    simpa only [mul_one] using (hi.scale ((H i)^2)).congr (fun X => mul_comm _ _)
  have he := Mean.univ (fun i => (hh i).scale (w i))
  have hl : Glide.Bound (fun X => law w C Y X * (mark w C Y H X)^2)
      (∑ i, w i*(H i)^2) := by
    have hb : Glide.Bound _ _ := ⟨he.integrable,he.value.le⟩
    apply hb.mono ((h.smooth Y).continuous.mul (hs.pow 2)).aestronglyMeasurable
      (fun X => mul_nonneg (h.pos Y X).le (sq_nonneg _))
    intro X
    have hx := (ht.pos X).centered (fun i _ => H i) 0
    simpa only [TiltMixed.obs,add_zero,sub_zero,neg_sq,numerator,mark,law,mul_assoc,Pi.mul_apply,Pi.pow_apply] using hx
  rw [memLp_two_iff_integrable_sq hs.aestronglyMeasurable,observed,
    (h.dens Y).integrable_iff,(h.dens Y).integral_formula]
  exact ⟨hl.int,hl.le⟩

#print axioms Proper.joint_eq
#print axioms Proper.action_joint
#print axioms Proper.mark_limit

end Sway
end
end Landau.Sharp
