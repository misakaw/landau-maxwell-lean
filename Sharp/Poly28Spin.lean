module
public import Sharp.Poly28Product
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

variable {x : Space d}

def heat (M : Space d) (f : Scalar d) (v : Space d) :=
  ∑ i, M i * D i (D i f) v

def radialSpin (f : Scalar d) (v : Space d) :=
  ∑ i, ∑ j, v i * rot i j (D j f) v

theorem spin_eq (hd : 2 ≤ d) {f : Space d → ℝ} (x : Space d) :
    radialSpin f x = ∑ i, ∑ j, order d * Velocity.tensor x i j * D i (D j f) x := by
  unfold radialSpin rot
  simp only [mul_sub,Finset.sum_sub_distrib]
  have he : (∑ i, ∑ j, x i * (x i * D j (D j f) x)) = ∑ j, r2 x * D j (D j f) x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by
      unfold r2
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
  rw [he]
  have hj (i j : Fin d) : order d * Velocity.tensor x i j =
      (if i = j then r2 x else 0) - x i*x j := by
    have hq := order_pos hd
    unfold Velocity.tensor
    field_simp
  simp_rw [hj,sub_mul]
  simp only [ite_mul,zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem backward_split (hd : 2 ≤ d) (M : Space d) (hf : ContDiff ℝ ∞ f) (x : Space d) :
    Velocity.backward M f x = heat M f x + (1/order d)*radialSpin f x -
      2 * Velocity.euler f x := by
  rw [backward_expansion M x hd hf,spin_eq hd]
  have hq := order_pos hd
  have he (i j : Fin d) : 1/order d * (order d * Velocity.tensor x i j * D i (D j f) x) =
      Velocity.tensor x i j * D i (D j f) x := by field_simp
  simp only [Finset.mul_sum,he,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,heat,Velocity.euler]
  ring

theorem heat_dx (M : Space d) (hf : ContDiff ℝ ∞ f) (x : Space d) (i : Fin d) :
    D i (heat M f) x = heat M (D i f) x := by
  unfold heat
  rw [D_sum i x _ (fun j v => M j * D j (D j f) v) (by intros; fun_prop)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [D_mul i x (f:=fun _ => M j) contDiff_const (by fun_prop),D_const,zero_mul,zero_add,
    D_comm i j x (smooth_D j hf)]
  rw [show D i (D j f) = D j (D i f) from funext fun v => D_comm i j v hf]

#print axioms spin_eq
#print axioms backward_split
#print axioms heat_dx

theorem spin_dx (hf : ContDiff ℝ ∞ f) (x : Space d) (i : Fin d) :
    D i (radialSpin f) x = radialSpin (D i f) x + 2 * ∑ j, rot i j (D j f) x := by
  unfold radialSpin
  have he (k j : Fin d) : D i (fun y => y k * rot k j (D j f) y) x =
      x k * rot k j (D j (D i f)) x +
      (if i=k then rot k j (D j f) x + x k * D j (D j f) x else 0) -
      (if i=j then x k * D k (D i f) x else 0) := by
    rw [D_mul i x (f:=fun v => v k) (by fun_prop) (by fun_prop),D_coord,
      D_rot k j i x (smooth_D j hf),
      show D i (D j f) = D j (D i f) from funext fun v => D_comm i j v hf]
    by_cases hj : i=j
    · subst j
      by_cases hi : i=k
      · subst k
        simp
        ring
      simp [hi]
      ring
    by_cases hi : i=k
    · subst k
      simp [hj]
      ring
    simp [hi,hj]
  rw [D_sum i x _ (fun k v => ∑ j, v k * rot k j (D j f) v) (by intros; fun_prop)]
  simp_rw [fun k => D_sum i x Finset.univ (fun j v => v k * rot k j (D j f) v)
    (by intros; fun_prop),he]
  have hh (k : Fin d) :
      (∑ j, if i=k then rot k j (D j f) x + x k * D j (D j f) x else 0) =
        if i=k then (∑ j, (rot k j (D j f) x + x k * D j (D j f) x)) else 0 := by
    by_cases h : i=k <;> simp [h]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,hh,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have hi : (∑ j, rot i j (D j f) x) = (∑ j, x i * D j (D j f) x) -
      ∑ j, x j * D j (D i f) x := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [rot,D_comm i j x hf]
  rw [hi]
  ring

theorem commuted (hd : 2 ≤ d) (M : Space d) (hf : ContDiff ℝ ∞ f)
    (x : Space d) (i : Fin d) :
    Velocity.backward M (D i f) x - D i (Velocity.backward M f) x =
      2 * D i f x - 2 * (1/order d) * ∑ j, rot i j (D j f) x := by
  have he : Velocity.backward M f = fun v => heat M f v +
      (1/order d)*radialSpin f v - 2 * Velocity.euler f v := funext (backward_split hd M hf)
  have hh : ContDiff ℝ ∞ (heat M f) := by unfold heat; fun_prop
  have hr : ContDiff ℝ ∞ (radialSpin f) := by unfold radialSpin; fun_prop
  rw [backward_split hd M (smooth_D i hf),he]
  simp (disch := fun_prop) only [D_sub,D_add,D_mul,D_const]
  rw [heat_dx M hf,spin_dx hf,D_euler i hf]
  ring

#print axioms spin_dx
#print axioms commuted

end Dual

end
end Landau.Sharp
