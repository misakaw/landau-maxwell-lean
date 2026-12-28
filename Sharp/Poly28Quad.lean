module
public import Sharp.Poly28Row
public import Sharp.Poly28Motion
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

def quad (q : Space d) (x : Space d) := ∑ i, (q i/2) * (x i)^2

theorem quad_poly (q : Space d) : Poly 2 (quad q) :=
  Poly.sum (F:=fun i x => (q i/2)*(x i)^2) Finset.univ fun i _ =>
    ((Poly.variable i).pow 2).smul _

theorem quad_D (q : Space d) (i : Fin d) : D i (quad q) = fun x => q i * x i := by
  funext x
  unfold quad
  rw [D_sum i x _ (fun j v => q j/2 * (v j)^2) (by intros; fun_prop)]
  rw [Finset.sum_eq_single i]
  · rw [D_mul i x (f:=fun _ => q i/2) contDiff_const (by fun_prop),D_const,
      D_pow i x (f:=fun v => v i) (by fun_prop),D_coord,ite_eq_left rfl]
    norm_num
    ring
  · intro j _ hj
    rw [D_mul i x (f:=fun _ => q j/2) contDiff_const (by fun_prop),D_const,
      D_pow i x (f:=fun v => v j) (by fun_prop),D_coord,ite_eq_right (Ne.symm hj)]
    ring
  simp

theorem linear_D (a : ℝ) (i j : Fin d) (x : Space d) :
    D i (fun y => a * y j) x = if i=j then a else 0 := by
  rw [D_mul i x (f:=fun _ => a) contDiff_const (by fun_prop),D_const,D_coord]
  split <;> ring

theorem quad_L (hd : 2 ≤ d) (M q : Space d) (x : Space d) :
    Velocity.backward M (quad q) x =
      ∑ i, (q i * M i + ((1/order d)*others q i - 2*q i) * (x i)^2) := by
  rw [backward_split hd M (quad_poly q).smooth]
  have he (i : Fin d) :
      ∑ j, x i * rot i j (D j (quad q)) x = (x i)^2 * others q i := by
    have hj (j : Fin d) : x i * rot i j (D j (quad q)) x =
        (x i)^2 * (q j-(if i=j then q j else 0)) := by
      rw [quad_D,rot,linear_D,linear_D,ite_eq_left rfl]
      split
      · next h => subst j; ring
      ring
    simp only [hj,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true,others]
  unfold heat radialSpin Velocity.euler
  simp_rw [he,quad_D,linear_D,ite_true]
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem quad_poly_trial (q : Space d) (hn : 2 ≤ n) :
    quad q ∈ tests d n := (quad_poly q).mono hn

def source (hn : 2 ≤ n) (q : ℝ → Space d) (t : ℝ) : Trial d n :=
  ⟨quad (q t),quad_poly_trial _ hn⟩

theorem source_cont {ι : Type*} [Fintype ι] {q : ℝ → Space d}
    {T : ℝ} (hn : 2 ≤ n)
    (hq : ∀ i, ContinuousOn (fun t => q t i) (Icc 0 T)) (B : Module.Basis ι ℝ (Trial d n)) :
    ContinuousOn (fun t => B.equivFun (source hn q t)) (Icc 0 T) := by
  let R : Fin d → Trial d n :=
    fun i => ⟨fun x => (x i)^2, ((Poly.variable i).pow 2).mono hn⟩
  have he (t : ℝ) : source hn q t = ∑ i, (q t i/2) • R i := by
    apply Subtype.ext
    funext x
    rw [trial_sum]
    rfl
  simp only [he,map_sum B.equivFun,map_smul B.equivFun]
  exact continuousOn_finsetSum _ fun i _ =>
    ((hq i).div_const 2).smul (continuousOn_const (c:=B.equivFun (R i)))

#print axioms quad_L
#print axioms source_cont

end Dual

end
end Landau.Sharp
