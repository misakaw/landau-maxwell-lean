module
public import Sharp.Lift29HotLocal
public import Sharp.Lift29HotEquation
public import Sharp.Lift29HotTransport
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

variable {q : Space d} {F : ℝ → Scalar d} {S : Set ℝ}

theorem move_grad (hd : 2 ≤ d) (k : Fin d)
    (h : Jet S t F (-Velocity.backward M (F t) + Dual.offset q z)) (hz : z k = 0) :
    Change M S t (fun s => D k (F s))
      (fun x => 2*D k (F t) x - (2/order d)*spinTotal k (F t) x + q k*x k) := by
  refine ⟨_,h.dx k,fun x => ?_⟩
  have he : D k (Dual.offset q z - Velocity.backward M (F t)) x =
      D k (Dual.offset q z) x - D k (Velocity.backward M (F t)) x :=
    D_sub k x (offset_poly q z).smooth (smooth_backward M (h.smooth t))
  simp only [neg_add_eq_sub,he,offset_D,hz,add_zero,spinTotal]
  linear_combination commuted hd M (h.smooth t) x k

variable {A : Scheme d} {W : ℝ → Form d}
  {e : ℝ → Space d} {L : ℝ → ℝ}

/-- Growth coefficient of the weighted first moment. -/
def growth (A : Scheme d) (k : Fin d) (L : ℝ → ℝ) (s : ℝ) :=
  -2 + 2*L s*(1/A.p s k)

def push (A : Scheme d) (k : Fin d) (e : ℝ → Space d) (s : ℝ) :=
  forcing k (A.p s) (e s)

theorem move_pair (hd : 2 ≤ d)
    (hw : Equation W A.M ν k e (growth A k L) T)
    (ht : t ∈ Ioc 0 T)
    (h : Jet S t F (-Velocity.backward (A.M t) (F t) + Dual.offset (A.q t) (push A k e t)))
    (hz : e t k = 0) :
    HasDerivWithinAt (fun s => W s (D k (F s)))
      (pairRate A (ν t) (W t) k t (L t) (e t) (F t)) S t := by
  have he : push A k e t k = 0 := by simp [push,forcing,hz]
  have hu := hw.move ht (move_grad hd k h he)
  have hh (W : Form d) :
      W (fun x => 2*D k (F t) x - (2/order d)*spinTotal k (F t) x + A.q t k*x k) =
      2*W (D k (F t)) - (2/order d)*W (spinTotal k (F t)) + A.q t k*W (fun x => x k) := by
    change W ((2:ℝ) • D k (F t) - (2/order d) • spinTotal k (F t) +
      A.q t k • (fun x => x k)) = _
    rw [map_add,map_sub,map_smul,map_smul,map_smul]
    rfl
  rw [hh] at hu
  convert hu using 1
  unfold growth pairRate
  ring

#print axioms move_pair

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
