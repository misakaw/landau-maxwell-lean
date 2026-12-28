module
public import Sharp.Weight28Base
public import Sharp.AxialTime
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

def track (μ : Measure (Space d)) (L : Fin d → Space d) (p : Space d) (T : ℝ) :
    Scheme d where
  L := L
  M := prescribed μ
  N := fun t => driftRate (prescribed μ t) (order d)
  p := evolve p T
  u := Axial.timeX
  c := fun t => Axial.r (Axial.timeX t)

theorem matrix_pos (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t) (i : Fin d) :
    0 < prescribed μ t i := by
  have ha : thermalFactor d t < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos (relaxationRate_pos hd)) ht)
  unfold prescribed
  linarith only [ha,mul_nonneg (thermalFactor_pos d t).le (hs.diffusivity_nonneg hd i)]

theorem track_valid (hd : 2 ≤ d) (hs : Standard μ) {L : Fin d → Space d}
    (hL : ∀ i, L i i = 0) {p : Space d} (hp : ∀ i, 0 < p i) (T : ℝ) :
    (track μ L p T).Valid T where
  dim := hd
  mask := hL
  initial := by simp [track,Axial.timeX]
  matrix t _ i := prescribed_derivative μ i t
  positive _ ht := matrix_pos hd hs ht.1
  weights _ ht := evolve_pos hd hp ht.2
  adjoint _ ht := evolve_slope hd hp ht.2
  clock t _ := Axial.timeX_deriv t
  speed := by simp only [track,Axial.timeX,Axial.r]; fun_prop

#print axioms track_valid

end Dual

end
end Landau.Sharp
