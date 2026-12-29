module
public import Sharp.Flex29Posterior
public import Sharp.Flex29Terms
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Sway
open Flex AngleMix
variable {d : ℕ}
variable {n : ℕ} {w : Fin n → ℝ}

def kernel (C : Fin n → (Mat d)) (Y : Fin n → Space d) :=
  fun i => normal (C i) (Y i)

def field (C : Fin n → (Mat d)) (Y : Fin n → Space d) :=
  fun i => score (C i) (Y i)

def law (w : Fin n → ℝ) (C : Fin n → (Mat d)) (Y : Fin n → Space d) :=
  density w (kernel C Y)

def action (w : Fin n → ℝ) (C : Fin n → (Mat d)) (Y V : Fin n → Space d) :=
  ∫ X, firstTermD w (kernel C Y) V (field C Y) X

def translated (Y V : Fin n → Space d) (t : ℝ) : Fin n → Space d := fun i => Y i + t • V i

structure Proper (w : Fin n → ℝ) (C : Fin n → (Mat d)) : Prop where
  wt : ∀ i, 0 ≤ w i
  tot : ∑ i, w i = 1
  spd : ∀ i, (C i).PosDef

def tang (C : Fin n → (Mat d)) (Y V : Fin n → Space d)
    (P : Fin n → (Mat d)) :=
  fun i X => scoreQuadratic (C i) (Y i) (V i) (P i) X

variable {C P : Fin n → (Mat d)} {Y H V : Fin n → Space d}

/-- The two terms coming from differentiating the law and its observed score. -/
def feedback (w : Fin n → ℝ) (C : Fin n → (Mat d)) (Y H V : Fin n → Space d)
    (P : Fin n → (Mat d)) :=
  (∫ X, secondTermD w (kernel C Y) H (field C Y) (tang C Y V P) X) +
    (∫ X, thirdTermD w (kernel C Y) H (field C Y) (tang C Y V P) X)

/-- The observed score is held fixed in the angular integration by parts. -/
def bias (w : Fin n → ℝ) (C : Fin n → (Mat d)) (Y H V : Fin n → Space d) :=
  ∫ X, secondTermD w (kernel C Y) H (field C Y) (tang C Y V 0) X

def cost (w : Fin n → ℝ) (C : Fin n → (Mat d)) (V : Fin n → Space d)
    (P : Fin n → (Mat d)) :=
  ∑ i, w i * (vdot (V i) ((C i)⁻¹ *ᵥ V i) +
    Matrix.trace (P i * (C i)⁻¹ * P i * (C i)⁻¹) / 2)

theorem Proper.tang_square (h : Proper w C) (Y V : Fin n → Space d)
    (hp : ∀ i, (P i).IsSymm) (i : Fin n) :
    Mean volume (vdot (V i) ((C i)⁻¹ *ᵥ V i) +
      Matrix.trace (P i * (C i)⁻¹ * P i * (C i)⁻¹) / 2)
      (fun X => kernel C Y i X * (tang C Y V P i X)^2) :=
  (mean_scoreQuadratic_sq (h.spd i) (Y i) (V i) (P i) (hp i)).congr
    fun _ => mul_comm _ _

theorem Proper.cost_mean (h : Proper w C) (Y V : Fin n → Space d)
    (hp : ∀ i, (P i).IsSymm) :
    Mean volume (cost w C V P)
      (fun X => ∑ i, w i * (kernel C Y i X * (tang C Y V P i X)^2)) :=
  Mean.univ fun i => (h.tang_square Y V hp i).scale (w i)

#print axioms Proper.cost_mean

end Sway
end
end Landau.Sharp
