module

public import Landau.GaussianCurve

@[expose] public section

/-!
# An explicit family of weak solutions

Both Gaussians change variance. The total mass, mean and covariance
remain normalized, so the nonlinear collision law is satisfied.
-/

namespace Landau.Velocity.Radial
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {d : ℕ} {φ : Space d → ℝ} {a b t s ε η : ℝ}

structure Blend (ε a b : ℝ) : Prop where
  pos : 0 < ε
  small : ε < 1
  left : 0 < a
  right : 0 < b
  normalized : (1-ε)*a + ε*b = 1

def two (ε a b : ℝ) (x : Space d) : ℝ := (1-ε)*gauss a x + ε*gauss b x
def path (ε a b t : ℝ) : Space d → ℝ := two ε (variance a t) (variance b t)

@[fun_prop] theorem two_smooth (ε a b : ℝ) : ContDiff ℝ ∞ (two (d := d) ε a b) := by
  unfold two
  fun_prop

theorem two_radial (ε a b : ℝ) (x y : Space d) (he : r2 x = r2 y) :
    two ε a b x = two ε a b y := by simp only [two,gauss,he]

theorem D_two (ε a b : ℝ) (i : Fin d) (x : Space d) :
    D i (two ε a b) x =
    (1-ε)*gauss a x * (-(x i)/a) + ε*gauss b x * (-(x i)/b) := by
  unfold two
  rw [D_add i x (by fun_prop) (by fun_prop),
    D_mul i x contDiff_const (smooth_gauss a),D_mul i x contDiff_const (smooth_gauss b),
    D_const,D_const,D_gauss,D_gauss]
  ring

theorem rot_two (ε a b : ℝ) (i j : Fin d) (x : Space d) : rot i j (two ε a b) x = 0 := by
  rw [rot,D_two,D_two]
  ring

namespace Blend

variable (h : Blend ε a b)
include h

theorem evolve (ht : 0 ≤ t) : Blend ε (variance a t) (variance b t) := by
  refine ⟨h.pos,h.small,var_pos h.left ht,var_pos h.right ht,?_⟩
  unfold variance
  linear_combination factor t * h.normalized

theorem positive (x : Space d) : 0 < two ε a b x :=
  add_pos (mul_pos (sub_pos.mpr h.small) (gauss_pos x h.left))
    (mul_pos h.pos (gauss_pos x h.right))

theorem mean (d : ℕ) : Mean volume 1 (two (d := d) ε a b) :=
  (((mean_gauss d h.left).scale (1-ε)).add
    ((mean_gauss d h.right).scale ε)).change_value (by ring)

theorem density (d : ℕ) : Density (two (d := d) ε a b) :=
  ⟨(h.mean d).integrable,fun x => (h.positive x).le⟩

theorem isotropic (d : ℕ) : Isotropic (densityMeasure (two (d := d) ε a b)) := by
  refine (h.density d).isotropic_of_mean (h.mean d) ?_ ?_
  · intro i
    have hm := ((mean_gauss_coord i h.left).scale (1-ε)).add
      ((mean_gauss_coord i h.right).scale ε)
    refine (hm.change_value (show _ = (0 : ℝ) by ring)).congr fun x => ?_
    unfold two
    ring
  · intro i j
    have hm := ((mean_gauss_pair i j h.left).scale (1-ε)).add
      ((mean_gauss_pair i j h.right).scale ε)
    have he : (1-ε)*(if i = j then a else 0) + ε*(if i = j then b else 0) =
        if i = j then (1 : ℝ) else 0 := by
      by_cases hij : i = j
      · simp only [ite_eq_left hij,h.normalized]
      · simp [hij]
    refine (hm.change_value he).congr fun x => ?_
    unfold two
    ring

theorem pair (hφ : Continuous φ) (hc : HasCompactSupport φ) (ht : 0 ≤ t) :
    pairing (densityPath (path ε a b) t) φ =
      (1-ε)*gaussPair (variance a t) φ + ε*gaussPair (variance b t) φ := by
  change (∫ x, φ x ∂densityMeasure (two ε (variance a t) (variance b t))) = _
  rw [((h.evolve ht).density d).integral_formula]
  have hm := ((mean_gaussPair (variance a t) hφ hc).scale (1-ε)).add
    ((mean_gaussPair (variance b t) hφ hc).scale ε)
  exact (hm.congr (g := fun x => two ε (variance a t) (variance b t) x * φ x)
    (fun x => by unfold two; ring)).value

theorem isotropicPath (hd : 2 ≤ d) :
    IsotropicPath (densityPath (path (d := d) ε a b)) where
  dim := hd
  iso t ht := (h.evolve ht).isotropic d
  cont φ hφ hc := by
    intro t ht
    exact (((pair_cont h.left hφ hc ht).const_mul (1-ε)).add
      ((pair_cont h.right hφ hc ht).const_mul ε)).continuousWithinAt.congr
        (fun _ hu => h.pair hφ hc hu) (h.pair hφ hc ht)
  ode φ hφ hc t ht := by
    rw [h.pair (smooth_backward _ hφ).continuous (compact_backward _ hc) ht.le]
    have hv := ((pair_deriv h.left hφ hc ht.le).const_mul (1-ε)).add
      ((pair_deriv h.right hφ hc ht.le).const_mul ε)
    apply hv.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with u hu
    exact h.pair hφ.continuous hc hu.le

theorem solution (hd : 2 ≤ d) : DensitySolution (path (d := d) ε a b) :=
  (h.isotropicPath hd).solution fun _ ht => (h.evolve ht).density d

end Blend

end
end Landau.Velocity.Radial
