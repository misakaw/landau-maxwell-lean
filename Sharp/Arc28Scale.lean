module
public import Sharp.Arc28Tail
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

namespace Bayes

variable {n : ℕ} {w : Fin n → ℝ} {R T : Fin n → Point2 → ℝ} {S : Fin n → Point2 → Point2}

variable {δ C K : ℝ} {P B : Sym} {Y m V W : Point2}

def poly (K : ℝ) (X : Point2) := K*(1+r2 X)^2

def ComponentCap (δ C K : ℝ) : Prop :=
  ∀ P B : Sym, ∀ Y m V W : Point2, Parameters δ C P B Y m V W →
    ∀ X : Point2, (∀ j, |P.score Y X j| ≤ poly K X) ∧ |P.logSpeed B Y m X| ≤ poly K X

theorem poly_ge (hk : 0 ≤ K) (X : Point2) : K ≤ poly K X :=
  le_mul_of_one_le_right hk (one_le_pow₀ (le_add_of_nonneg_right (r2_nonneg X)))

theorem ComponentCap.spread (hb : ComponentCap δ C K) (hk : 0 ≤ K) (hc : C ≤ K)
    (hp : Parameters δ C P B Y m V W) (X : Point2) :
    (∀ j, |P.score Y X j| ≤ poly K X) ∧ |P.logSpeed B Y m X| ≤ poly K X ∧
    (∀ j, |D j (P.logSpeed B Y m) X| ≤ 9*poly K X) ∧
    (∀ j, |V j| ≤ poly K X) ∧ (∀ j, |W j| ≤ poly K X) := by
  have h := hb P B Y m V W hp
  have hv : ‖V‖+‖W‖ ≤ poly K X := hp.shift.trans (hc.trans (poly_ge hk _))
  refine ⟨(h X).1,(h X).2,?_,?_,?_⟩
  · exact fun j => gradient_of_quadratic_bound hk (Fields.quadratic_speed _ _ _ _)
      (fun Z => (h Z).2) j X
  · intro j
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm V j).trans ((le_add_of_nonneg_right (norm_nonneg W)).trans hv)
  intro j
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm W j).trans ((le_add_of_nonneg_left (norm_nonneg V)).trans hv)

#print axioms ComponentCap.spread

end Bayes

end Arc

end
end Landau.Sharp
