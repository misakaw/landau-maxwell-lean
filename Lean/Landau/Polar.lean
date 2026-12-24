module

public import Landau.AngularFrame
public import Landau.Regular

@[expose] public section

/-!
# From Cartesian scores to angular derivatives

The case of zero speed is included. Any unit normal can be used there,
since the projected first and second derivatives then vanish.
-/

namespace Landau.Angular
open Velocity
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000

variable {d : ℕ}

def polar (r : ℝ) (n p : Vec d) (W : Arr d) : Jet d :=
  let b := fun i => dot (W i) n
  ⟨n, fun i => r*(p i - n i*dot n p),
   fun i j => r^2*(W i j - n i*b j - n j*b i + n i*n j*dot b n)
              - r*dot n p * proj n i j⟩

theorem polar_frame (r : ℝ) (n p : Vec d) (W : Arr d)
    (hn : dot n n = 1) (hw : ∀ i j, W i j = W j i) : (polar r n p W).Frame := by
  let b := fun i => dot (W i) n
  constructor
  · refine ⟨hn,?_,?_⟩
    · change (∑ i, r*(p i - n i*dot n p)*n i) = 0
      calc
        _ = r * (dot p n - dot n p * dot n n) := by
          unfold dot
          rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [dot_comm p n,hn]; ring
    · intro i
      calc
        _ = r^2*(dot (W i) n - n i*dot b n - b i*dot n n + n i*dot b n*dot n n) -
            r*dot n p * dot (proj n i) n := by
          change (∑ j, (r^2*(W i j - n i*b j - n j*b i + n i*n j*dot b n) -
            r*dot n p * proj n i j)*n j) = _
          rw [show dot (W i) n - n i*dot b n - b i*dot n n + n i*dot b n*dot n n =
            ∑ j, (W i j*n j - n i*(b j*n j) - b i*(n j*n j) +
              n i*dot b n*(n j*n j)) by
              simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]; rfl]
          change _ = _ - _ * ∑ j, proj n i j*n j
          rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [proj_dot,hn]; unfold b; ring
  · intro i j
    dsimp [polar]
    rw [hw i j,proj_symm n i j]
    ring

/-- First rotations in coordinates x = rn. -/
theorem polar_F (r : ℝ) (n p : Vec d) (W : Arr d) (i j : Fin d) :
    (polar r n p W).F i j = r*n i*p j - r*n j*p i := by
  dsimp [polar,Jet.F,wedge]
  ring

def variation (v p : Vec d) (W : Arr d) (j k l : Fin d) :=
  ident d j k * p l + v k * W j l - (ident d j l * p k + v l * W j k)

/-- Differentiating the angular first derivative changes both the field and its coefficients. -/
theorem polar_A (r : ℝ) (n p : Vec d) (W : Arr d) (i j k l : Fin d) :
    (polar r n p W).A i j k l =
    r*n i * variation (fun a => r*n a) p W j k l -
    r*n j * variation (fun a => r*n a) p W i k l := by
  dsimp [polar,Jet.A,Jet.U,wedge,proj,tensor,variation]
  ring

theorem radial_unit (hd : 0 < d) (x : Space d) :
    ∃ n : Vec d, dot n n = 1 ∧ ∀ i, x i = Real.sqrt (r2 x) * n i := by
  rcases (r2_nonneg x).eq_or_lt with h|h
  · let i₀ : Fin d := ⟨0,hd⟩
    refine ⟨e i₀,?_,?_⟩
    · simp [dot,e]
    · intro i
      have hi : (x i)^2 ≤ r2 x :=
        Finset.single_le_sum (f := fun a => (x a)^2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
      rw [← h,Real.sqrt_zero,zero_mul]
      nlinarith
  · have hr := Real.sqrt_pos_of_pos h
    refine ⟨fun i => x i / Real.sqrt (r2 x),?_,?_⟩
    · unfold dot
      simp only [← pow_two, div_pow, Real.sq_sqrt h.le]
      simp only [div_eq_mul_inv,← Finset.sum_mul]
      change r2 x*(r2 x)⁻¹ = 1
      exact mul_inv_cancel₀ h.ne'
    · intro i
      dsimp
      field_simp

def normal (hd : 0 < d) (x : Space d) := (radial_unit hd x).choose
theorem normal_unit (hd : 0 < d) (x : Space d) : dot (normal hd x) (normal hd x) = 1 :=
  (radial_unit hd x).choose_spec.1
theorem coord_normal (hd : 0 < d) (x : Space d) (i : Fin d) :
    x i = Real.sqrt (r2 x) * normal hd x i :=
  (radial_unit hd x).choose_spec.2 i

def sphereJet (hd : 0 < d) (u : Space d → ℝ) (x : Space d) : Jet d :=
  polar (Real.sqrt (r2 x)) (normal hd x) (fun i => D i u x) (fun i j => D i (D j u) x)

theorem sphere_frame (hd : 0 < d) {u : Space d → ℝ} (hu : ContDiff ℝ ∞ u) (x : Space d) :
    (sphereJet hd u x).Frame :=
  polar_frame _ _ _ _ (normal_unit hd x) (fun i j => D_comm i j x hu)

theorem sphere_F (hd : 0 < d) (u : Space d → ℝ) (x : Space d) (i j : Fin d) :
    (sphereJet hd u x).F i j = rot i j u x := by
  unfold sphereJet rot
  rw [polar_F,← coord_normal,← coord_normal]

theorem sphere_A (hd : 0 < d) {u : Space d → ℝ} (hu : ContDiff ℝ ∞ u)
    (x : Space d) (i j k l : Fin d) :
    (sphereJet hd u x).A i j k l = rot i j (rot k l u) x := by
  unfold sphereJet
  rw [polar_A]
  have hx : (fun a => Real.sqrt (r2 x) * normal hd x a) = x :=
    funext fun _ => (coord_normal hd x _).symm
  rw [hx,← coord_normal,← coord_normal]
  unfold variation ident rot
  simp (disch := fun_prop) only [D_sub,D_mul,D_coord]

end
end Landau.Angular
