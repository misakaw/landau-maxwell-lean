module

public import Landau.Casimir
public import Landau.AngularAverage

@[expose] public section

/-!
# Two angular divergence identities from actual derivatives

All third derivatives are under the same radial cutoff. The Casimir
commutator is zero pointwise after summing, so only first and second
derivatives enter the resulting integrals.
-/

namespace Landau.Velocity
open MeasureTheory Angular
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000

variable {d : ℕ} {u : Space d → ℝ}

theorem Cancel.half_sum {F : Fin d → Fin d → Space d → ℝ}
    (h : ∀ i j, Cancel u (F i j)) : Cancel u (fun x => half fun i j => F i j x) := by
  have h₁ := Cancel.sum (s := Finset.univ) (F := fun i x => ∑ j, F i j x)
    (fun i _ => Cancel.sum (s := Finset.univ) (F := F i) fun j _ => h i j)
  exact (h₁.const_mul (1/2)).congr fun x => by unfold half; ring

namespace Rotation

variable (u : Space d → ℝ) (x : Space d)
def V := half (fun i j => (rot i j u x)^2)
def T := half (fun i j => rot i j (rot i j u) x)
def N := half (fun k l => half (fun i j => (rot i j (rot k l u) x)^2))
def Y := half (fun k l => rot k l u x * half
  (fun i j => rot i j u x * rot i j (rot k l u) x))

variable {u}

theorem jet_equalities (hd : 0 < d) (hu : ContDiff ℝ ∞ u) :
    (sphereJet hd u x).V = V u x ∧ (sphereJet hd u x).D = T u x ∧
    (sphereJet hd u x).B + ((d:ℝ)-1-1)*(sphereJet hd u x).V = N u x ∧
    (sphereJet hd u x).T = Y u x := by
  have hf := sphere_frame hd hu x
  have h₁ := hf.norm_F
  have h₂ := hf.trace_A
  have h₃ := hf.sum_norm_A
  have h₄ := hf.sum_F_dot_A
  unfold contract at h₁ h₃ h₄
  simp only [sphere_F,sphere_A hd hu] at h₁ h₂ h₃ h₄
  unfold V T N Y
  simp only [pow_two]
  exact ⟨h₁.symm,h₂.symm,h₃.symm,h₄.symm⟩

theorem cubic (hu : ContDiff ℝ ∞ u) :
    Cancel u (fun x => T u x * V u x + 2*Y u x + (V u x)^2) := by
  have h (i j k l : Fin d) :
      Cancel u (fun x =>
        rot i j (rot i j u) x * (rot k l u x)^2 +
        2*(rot k l u x * (rot i j u x * rot i j (rot k l u) x)) +
        (rot i j u x)^2 * (rot k l u x)^2) := by
    have hp := smooth_rot i j hu
    have hq := smooth_rot k l hu
    apply (rotation i j hu (hp.mul (hq.mul hq))).congr
    intro y
    rw [rot_mul i j y hp (hq.mul hq),rot_mul i j y hq hq]
    ring
  have hk (k l : Fin d) :
      Cancel u (fun x =>
        T u x * (rot k l u x)^2 +
        2*(rot k l u x * half (fun i j => rot i j u x * rot i j (rot k l u) x)) +
        V u x * (rot k l u x)^2) := by
    apply (Cancel.half_sum (fun i j => h i j k l)).congr
    intro y
    rw [half_add,half_add,half_mul_right,half_mul,half_mul,half_mul_right]
    rfl
  apply (Cancel.half_sum hk).congr
  intro y
  rw [half_add,half_add,half_mul,half_mul,half_mul,pow_two (V u y)]
  rfl

theorem second (hu : ContDiff ℝ ∞ u) :
    Cancel u (fun x => N u x - (T u x)^2 + Y u x - T u x*V u x) := by
  have h (i j k l : Fin d) :
      Cancel u (fun x =>
        (rot i j (rot i j (rot k l u)) x - rot k l (rot i j (rot i j u)) x) * rot k l u x +
        (rot i j (rot k l u) x)^2 - rot i j (rot i j u) x * rot k l (rot k l u) x +
        rot k l u x * (rot i j u x * rot i j (rot k l u) x) -
        rot i j (rot i j u) x * (rot k l u x)^2) := by
    have hp := smooth_rot i j hu
    have hq := smooth_rot k l hu
    have hl := rotation i j hu ((smooth_rot i j hq).mul hq)
    have hr := rotation k l hu ((smooth_rot i j hp).mul hq)
    apply (hl.sub hr).congr
    intro y
    rw [rot_mul i j y (smooth_rot i j hq) hq,rot_mul k l y (smooth_rot i j hp) hq]
    ring
  have hk (k l : Fin d) :
      Cancel u (fun x => half (fun i j => (rot i j (rot k l u) x)^2) -
        T u x * rot k l (rot k l u) x +
        rot k l u x * half (fun i j => rot i j u x * rot i j (rot k l u) x) -
        T u x * (rot k l u x)^2) := by
    apply (Cancel.half_sum (fun i j => h i j k l)).congr
    intro y
    rw [half_sub,half_add,half_sub,half_add,half_mul_right,casimir k l y hu,zero_mul,
      zero_add,half_mul_right,half_mul,half_mul_right]
    rfl
  apply (Cancel.half_sum hk).congr
  intro y
  rw [half_sub,half_add,half_sub,half_mul,half_mul,pow_two (T u y)]
  rfl

end Rotation
end
end Landau.Velocity
