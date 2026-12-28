module
public import Sharp.TriMoment28Spin
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

namespace Angular

variable {d C : ℝ} {f g : ℝ → ℝ} {N : ℕ}

theorem uniform_add (f g : BoolPattern N → ℝ) :
    Arc.uniform (fun σ => f σ + g σ) = Arc.uniform f + Arc.uniform g := by
  simp only [Arc.uniform,Finset.sum_add_distrib,mul_add]

theorem uniform_scale (k : ℝ) (f : BoolPattern N → ℝ) :
    Arc.uniform (fun σ => k * f σ) = k * Arc.uniform f := by
  unfold Arc.uniform
  rw [← Finset.mul_sum,mul_left_comm]

theorem uniform_sub (f g : BoolPattern N → ℝ) :
    Arc.uniform (fun σ => f σ - g σ) = Arc.uniform f - Arc.uniform g := by
  simp only [Arc.uniform,Finset.sum_sub_distrib,mul_sub]

theorem uniform_mono {f g : BoolPattern N → ℝ} (h : ∀ σ, f σ ≤ g σ) :
    Arc.uniform f ≤ Arc.uniform g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => h i)) (by positivity)

theorem uniform_bound {f : BoolPattern N → ℝ} (h : ∀ σ, |f σ| ≤ C) :
    |Arc.uniform f| ≤ C := by
  have hu := uniform_mono (fun σ => (abs_le.mp (h σ)).2)
  have hl := uniform_mono (fun σ => (abs_le.mp (h σ)).1)
  rw [uniform_const] at hu hl
  exact abs_le.mpr ⟨hl,hu⟩

/-- A first-order Taylor estimate with the same bound for every translate. -/
def Remainder (C : ℝ) (f g : ℝ → ℝ) :=
  ∀ u v, |f u - f v - (u-v)*g v| ≤ C*(u-v)^2

theorem Remainder.shift (hf : Remainder C f g) (b : ℝ) :
    Remainder C (fun u => f (u+b)) (fun u => g (u+b)) := by
  intro u v
  simpa only [add_sub_add_right_eq_sub] using hf (u+b) (v+b)

def pair (f g : ℝ → ℝ) (a u : ℝ) :=
  (a*(f (u+a)-f (u+ -a))-a^2*(g (u+a)+g (u+ -a)))/2

theorem Remainder.pair (hf : Remainder C f g)
    {a : ℝ} (ha : |a| ≤ d) (u : ℝ) :
    |Angular.pair f g a u| ≤ 2*C*d*a^2 := by
  let v := u+a
  let w := u+ -a
  let R := fun x y => f x - f y - (x-y)*g y
  have he : Angular.pair f g a u = a * (R v w - R w v)/4 := by
    unfold Angular.pair R v w
    ring
  have hv : |R v w| ≤ 4*C*a^2 := by
    apply le_trans (hf _ _)
    unfold v w
    exact le_of_eq (by ring)
  have hw : |R w v| ≤ 4*C*a^2 := by
    apply le_trans (hf _ _)
    unfold v w
    exact le_of_eq (by ring)
  rw [he,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  have hs := (abs_sub _ _).trans (add_le_add hv hw)
  have hp := mul_le_mul ha hs (abs_nonneg _) ((abs_nonneg a).trans ha)
  linarith only [hp]

def defect (a : ℕ → ℝ) (i : ℕ) (f g : ℝ → ℝ) := Arc.uniform (fun σ =>
  spin a i σ * f (spin a i σ) - budget a i * g (spin a i σ))

theorem defect_step (a : ℕ → ℝ) (i : ℕ) (f g : ℝ → ℝ) :
    defect a (i+1) f g =
      (defect a i (fun t => f (t+a i)) (fun t => g (t+a i)) +
       defect a i (fun t => f (t+ -a i)) (fun t => g (t+ -a i)))/2 +
      Arc.uniform (fun σ => pair f g (a i) (spin a i σ)) := by
  unfold defect
  rw [Arc.uniform_succ,← uniform_add,← uniform_add]
  simp only [spin,Fin.cons_zero,Fin.cons_succ,ite_true,Bool.false_eq_true,ite_false,budget_step]
  rw [div_eq_inv_mul,div_eq_inv_mul,← uniform_scale,← uniform_scale,← uniform_add]
  apply congrArg Arc.uniform
  funext σ
  unfold pair
  ring

theorem Remainder.defect_le (hf : Remainder C f g)
    (a : ℕ → ℝ) (ha : ∀ j, |a j| ≤ d) (i : ℕ) :
    |defect a i f g| ≤ 2*C*d*budget a i := by
  induction i generalizing f g with
  | zero => simp [defect,Arc.uniform,spin,budget]
  | succ i ih =>
    have hu := ih (hf.shift (a i))
    have hv := ih (hf.shift (-a i))
    have hp := uniform_bound (fun σ => hf.pair (ha i) (spin a i σ))
    rw [defect_step,budget_step]
    apply le_trans (abs_add_le _ _)
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hh := (abs_add_le _ _).trans (add_le_add hu hv)
    linarith only [hh,hp]

theorem Remainder.stein (hf : Remainder C f g)
    (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 0 < N) :
    |Arc.uniform (fun σ => angle q N σ * f (angle q N σ)) -
      budget (jumps q N) N * Arc.uniform (fun σ => g (angle q N σ))| ≤
      2*C*Real.sqrt (2/N)*budget (jumps q N) N := by
  have he := hf.defect_le _ (jump_bound hq hn) N
  rw [defect,uniform_sub,uniform_scale] at he
  exact he

end Angular

#print axioms Angular.Remainder.stein

end
end Landau.Sharp.TriMoment
