module
public import Sharp.Energy28Shift
public import Sharp.Aniso29MovingHeat
public import Sharp.Lift29HotShift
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

namespace SplitHeat
namespace Hot
open Turn
variable {d n m : ℕ} {x z M p : Space d} {f g : Scalar d} {i j k : Fin d}
  {ν : Curve d} {μ : Measure (Space d)} {t s a b T r P l c v u : ℝ}

variable {q : Space d} {S : Set ℝ} {F : ℝ → Scalar d}

def reset (t : ℝ) (z : Space d) (F : ℝ → Scalar d) (s : ℝ) (x : Space d) :=
  F s x - (s-t)*Dual.offset 0 z x

theorem reset_self (t : ℝ) (z : Space d) (F : ℝ → Scalar d) :
    reset t z F t = F t := by
  funext x
  simp [reset]

theorem reset_jet (h : Jet S t F (-Velocity.backward M (F t) + Dual.offset q z)) :
    Jet S t (reset t z F) (-Velocity.backward M (reset t z F t) + quad q) := by
  rw [reset_self]
  have hu : HasDerivWithinAt (fun s => s-t) 1 S t := (hasDerivAt_id' t).hasDerivWithinAt.sub_const t
  have he := h.sub (Jet.term hu (offset_poly 0 z))
  convert he using 1
  · rfl
  funext x
  simp [Dual.offset,quad,← add_assoc]

theorem reset_diag (hf : ContDiff ℝ ∞ (F s)) (t : ℝ) (z : Space d) (i : Fin d) (x : Space d) :
    D i (D i (reset t z F s)) x = D i (D i (F s)) x := by
  have hh : D i (reset t z F s) = fun v => D i (F s) v - (s-t)*z i := by
    funext v
    unfold reset
    rw [D_sub i v hf (contDiff_const.mul (offset_poly 0 z).smooth),
      D_mul i v (f:=fun _ => s-t) contDiff_const (offset_poly 0 z).smooth,D_const,offset_D]
    simp
  rw [hh,D_sub i x (smooth_D i hf) contDiff_const,D_const,sub_zero]

theorem reset_heat (hf : ∀ s, ContDiff ℝ ∞ (F s)) (t : ℝ) (z : Space d)
    (k : Fin d) (a b : ℝ → ℝ) :
    (fun s x => b s * Delta.lap (reset t z F s) x +
      (a s-b s)*Delta.hess k k (reset t z F s) x) =
    (fun s x => b s * Delta.lap (F s) x + (a s-b s)*Delta.hess k k (F s) x) := by
  funext s x
  simp only [Delta.lap,Delta.hess,reset_diag (hf s)]

#print axioms reset_jet
#print axioms reset_heat

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
