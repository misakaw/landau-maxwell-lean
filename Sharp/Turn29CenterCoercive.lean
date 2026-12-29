module
public import Sharp.Turn29FrameBase
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Turn

namespace Center
open Landau.Sharp.Dual.Turn.Frame
variable {d n : ℕ} {x z M p : Space d} {f : Scalar d} {i j k : Fin d}
  {ν : Curve d} {t s a b T r P : ℝ}

def gradRate (M : Space d) (f : Scalar d) (x g : Space d) :=
  ∑ i, (2*g i*(2*g i-2*(1/order d)*axis f x i) + 2*form M (D i f) x)

def heatSum (M : Space d) (f : Scalar d) (x : Space d) :=
  ∑ j, ∑ i, M i*(D i (D j f) x)^2

theorem one_row (hd : 2 ≤ d) (i : Fin d) (x : Space d) (f : Scalar d) (g : ℝ) :
    0 ≤ 2*g*(2*g-2*(1/order d)*axis f x i) +
      (1/order d) * (∑ j, (rot i j (D j f) x)^2) := by
  have hq := order_pos hd
  have h := row_square (p:=fun _ => (1:ℝ)) (i:=i) (z:=fun j => rot i j (D j f) x)
    (L:=fun _ _ => 0) (fun _ => zero_lt_one) rfl (by simp [rot]) (2*g) 0
  simp only [others,div_one,one_mul,mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),
    add_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  change 2*(2*g)*axis f x i ≤ _ + (2*g)^2*order d at h
  field_simp
  linarith only [h]

/-- After commuting the gradient, all the heat and at least half of
the angular energy remain. -/
theorem coercive (hd : 2 ≤ d) (M : Space d) (f : Scalar d) (x g : Space d) :
    2*heatSum M f x + (1/order d)*area f x ≤ gradRate M f x g := by
  have h := Finset.sum_nonneg (s:=Finset.univ) fun i _ => one_row hd i x f (g i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at h
  rw [Finset.sum_comm (f:=fun i j => (rot i j (D j f) x)^2)] at h
  have hr : (∑ j, ∑ i, (rot i j (D j f) x)^2) ≤ area f x :=
    Finset.sum_le_sum fun j _ => axis_form j (D j f) x
  have hh := mul_le_mul_of_nonneg_left hr (one_div_pos.mpr (order_pos hd)).le
  unfold heatSum gradRate
  unfold area at hh ⊢
  simp only [form,Finset.sum_add_distrib,← Finset.mul_sum]
  linarith only [h,hh]

theorem heat_one (hm : ∀ a, 0 ≤ M a) (i j : Fin d) (f : Scalar d) (x : Space d) :
    M i*(D i (D j f) x)^2 ≤ heatSum M f x := by
  let E := fun a b => M b * (D b (D a f) x)^2
  have h (a b : Fin d) : 0 ≤ E a b := mul_nonneg (hm _) (sq_nonneg _)
  exact (Finset.single_le_sum (f:=E j) (fun b _ => h j b) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f:=fun a => ∑ b, E a b)
      (fun a _ => Finset.sum_nonneg fun b _ => h a b) (Finset.mem_univ j))

#print axioms coercive
#print axioms heat_one

end Center
end Turn
end Dual
end
end Landau.Sharp
