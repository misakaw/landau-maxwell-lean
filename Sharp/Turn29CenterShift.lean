module
public import Sharp.Turn29CenterCoercive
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

variable {S : Set ℝ} {F : ℝ → Scalar d}

theorem coordinate (hd : 2 ≤ d) (h : Jet S t F (-Velocity.backward M (F t) + quad 0))
    (i : Fin d) :
    Change M S t (fun r => D i (F r))
      (fun x => 2*D i (F t) x - 2*(1/order d)*axis (F t) x i) := by
  refine ⟨_,h.dx i,fun y => ?_⟩
  have he : D i (quad 0 - Velocity.backward M (F t)) y =
      D i (quad (0:Space d)) y - D i (Velocity.backward M (F t)) y :=
    D_sub i y (quad_poly 0).smooth (smooth_backward _ (h.smooth t))
  simp only [neg_add_eq_sub,he,quad_D,Pi.zero_apply,zero_mul]
  unfold axis
  linear_combination commuted hd M (h.smooth t) y i

theorem constant {c : ℝ → ℝ} {w : ℝ} (hd : 2 ≤ d)
    (hc : HasDerivWithinAt c w S t) :
    Change M S t (fun r _ => c r) (fun _ => w) := by
  refine ⟨_,Jet.const hc,fun x => ?_⟩
  rw [backward_split hd _ (by fun_prop)]
  have hz (i : Fin d) : D i (fun _ => c t) = fun _ => (0:ℝ) := by funext y; rw [D_const]
  simp [heat,radialSpin,rot,Velocity.euler,hz,D_const]

theorem squared (h : Change M S t F f) :
    Change M S t (fun r x => (F r x)^2)
      (fun x => 2*F t x*f x + 2*form M (F t) x) := by
  obtain ⟨g,hg,he⟩ := h
  refine ⟨_,hg.sq,fun x => ?_⟩
  rw [product_square M (hg.smooth t)]
  linear_combination 2*F t x * he x

def shifted (L : Space d) (f : Scalar d) (x : Space d) (i : Fin d) :=
  D i f x-L i

def square (L : Space d) (f : Scalar d) (x : Space d) :=
  ∑ i, (shifted L f x i)^2

theorem square_change (hd : 2 ≤ d) (h : Jet S t F (-Velocity.backward M (F t) + quad 0))
    {L : ℝ → Space d} (hL : ∀ i, HasDerivWithinAt (fun s => L s i) (2*L t i) S t) :
    Change M S t (fun s => square (L s) (F s))
      (fun x => gradRate M (F t) x (shifted (L t) (F t) x)) := by
  have hc (i : Fin d) := squared ((coordinate hd h i).sub (constant hd (hL i)))
  convert Change.sum hc using 1
  · rfl
  funext x
  unfold gradRate
  refine Finset.sum_congr rfl fun i _ => ?_
  have he (j : Fin d) : D j (fun x => D i (F t) x - L t i) x = D j (D i (F t)) x := by
    rw [D_sub j x (smooth_D i (h.smooth t)) (by fun_prop),D_const,sub_zero]
  simp only [shifted,form,rot,he]
  ring

#print axioms coordinate
#print axioms square_change

end Center
end Turn
end Dual
end
end Landau.Sharp
