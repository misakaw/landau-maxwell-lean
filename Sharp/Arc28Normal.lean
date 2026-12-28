module
public import Sharp.Arc28Congruence
public import Sharp.AngleMix28Gaussian
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


open AngleMix

namespace Sym

def normal (P : Sym) (Y X : Point2) :=
  (Real.sqrt P.det)⁻¹ * ((Real.sqrt (Real.pi * 2))⁻¹ ^ 2 *
    Real.exp (-P.prec.form (X 0-Y 0) (X 1-Y 1)/2))

def score (P : Sym) (Y X : Point2) : Point2 :=
  ![P.prec.a*(X 0-Y 0)+P.prec.b*(X 1-Y 1),P.prec.b*(X 0-Y 0)+P.prec.c*(X 1-Y 1)]

theorem Pos.normal_pos {P : Sym} (hp : P.Pos) (Y X : Point2) : 0 < P.normal Y X := by
  have hd := hp.2
  unfold normal
  positivity

theorem Pos.prec_pos {P : Sym} (hp : P.Pos) : P.prec.Pos := by
  have ht : P.a*P.c = P.det+P.b^2 := by unfold det; ring
  have hc : 0 < P.c := pos_of_mul_pos_right
    (ht.trans_gt (add_pos_of_pos_of_nonneg hp.2 (sq_nonneg _))) hp.1.le
  refine ⟨mul_pos (one_div_pos.mpr hp.2) hc,?_⟩
  rw [prec,det_times,show P.adj.det = P.det by unfold adj det; ring]
  exact mul_pos (pow_pos (one_div_pos.mpr hp.2) _) hp.2

end Sym

#print axioms Sym.Pos.normal_pos

end Arc

end
end Landau.Sharp
