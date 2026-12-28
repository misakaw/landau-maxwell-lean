module
public import Sharp.Arc28First
public import Sharp.AngleMix28Integrability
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

def grad (F : Point2 → ℝ) (X : Point2) (j : Fin 2) := D j F X

theorem post_smooth (hp : ∀ X, TiltMixed.Positive w R X)
    (hr : ∀ i, ContDiff ℝ ∞ (R i)) (ht : ∀ i, ContDiff ℝ ∞ (T i)) :
    ContDiff ℝ ∞ (posterior w R T) := by
  apply ContDiff.div
  · exact ContDiff.sum fun i _ => (contDiff_const.mul (hr i)).mul (ht i)
  · exact ContDiff.sum fun i _ => contDiff_const.mul (hr i)
  · exact fun X => (hp X).pos.ne'

theorem post_gradient (hp : ∀ X, TiltMixed.Positive w R X)
    (hr : ∀ i, ContDiff ℝ ∞ (R i)) (ht : ∀ i, ContDiff ℝ ∞ (T i))
    (hs : ∀ i j X, D j (R i) X = -(R i X * S i X j)) (j : Fin 2) (X : Point2) :
    D j (posterior w R T) X =
      posterior w R (fun i => D j (T i)) X +
      posterior w R (fun i Z => -S i Z j * T i Z) X -
      posterior w R (fun i Z => -S i Z j) X * posterior w R T X := by
  let A : ℝ → Fin n → Point2 → ℝ := fun q i Z => R i (Function.update Z j q)
  let B : ℝ → Fin n → Point2 → ℝ := fun q i Z => T i (Function.update Z j q)
  let U : Fin n → Point2 → ℝ := fun i Z => -S i Z j
  have ha : density w (A (X j)) X ≠ 0 := by
    simpa [density,A] using (hp X).pos.ne'
  have hda (i : Fin n) : HasDerivAt (fun q => A q i X) (A (X j) i X*U i X) (X j) := by
    have h := contDiff_coordinateGradient (hr i) X j
    change HasDerivAt _ (D j (R i) X) _ at h
    rw [hs] at h
    simpa [A,U] using h
  have hdb (i : Fin n) : HasDerivAt (fun q => B q i X) (D j (T i) X) (X j) :=
    contDiff_coordinateGradient (ht i) X j
  have hh := posterior_hasDerivAt_of_component w A B (fun i => D j (T i)) U
    (X j) X ha hda hdb
  have h := contDiff_coordinateGradient (post_smooth hp hr ht) X j
  have he := h.unique hh
  simpa [posterior,numerator,density,A,B,U] using he

theorem post_growth (hp : ∀ X, TiltMixed.Positive w R X)
    (hr : ∀ i, ContDiff ℝ ∞ (R i)) (ht : ∀ i, ContDiff ℝ ∞ (T i))
    (hs : ∀ i j X, D j (R i) X = -(R i X * S i X j))
    (hsb : ∀ i j, HasPolynomialGrowth (fun X => S i X j) 1)
    (htb : ∀ i, HasPolynomialGrowth (T i) 2)
    (hdb : ∀ i j, HasPolynomialGrowth (D j (T i)) 3) (j : Fin 2) :
    HasPolynomialGrowth (D j (posterior w R T)) 3 := by
  have h₀ := posterior_hasPolynomialGrowth w R (fun i => D j (T i)) 3 hp fun i => hdb i j
  have h₁ := posterior_hasPolynomialGrowth w R (fun i X => -S i X j*T i X) 3 hp
    fun i => (hsb i j).neg.mul (htb i)
  have h₂ := (posterior_hasPolynomialGrowth w R (fun i X => -S i X j) 1 hp
    fun i => (hsb i j).neg).mul (posterior_hasPolynomialGrowth w R T 2 hp htb)
  rw [show D j (posterior w R T) = _ from funext (post_gradient hp hr ht hs j)]
  simp only [sub_eq_add_neg]
  exact (h₀.add h₁).add h₂.neg

#print axioms post_smooth
#print axioms post_gradient
#print axioms post_growth

end Bayes

end Arc

end
end Landau.Sharp
