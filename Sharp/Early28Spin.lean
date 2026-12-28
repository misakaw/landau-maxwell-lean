module
public import Sharp.Early28Paid
public import Sharp.Early28Heat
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

namespace Early
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T : ℝ}

def amp (μ₀ : Measure (Space 3)) (k : Fin 3) (s : ℝ) (i : Fin 3) :=
  α μ₀ k s (Axial.timeX s) (diffusivity μ₀ k*s) (1/2) i

def signed (k : Fin 3) (s : ℝ) (i : Fin 3) := β k (Axial.timeX s) (1/2) i

def edge (μ₀ : Measure (Space 3)) (k : Fin 3) (s : ℝ) (j i : Fin 3) (m : ℝ) :=
  angle (clockVar μ₀ s j) (meanSq μ₀ s j) (amp μ₀ k s j) (signed k s j)
    (amp μ₀ k s i) (Axial.r (Axial.timeX s)) m

def miss (μ₀ : Measure (Space 3)) (k : Fin 3) (s : ℝ) (i j : Fin 3) :=
  (amp μ₀ k s i - amp μ₀ k s j)*(clockTemp μ₀ s i - clockTemp μ₀ s j) +
  (signed k s i - amp μ₀ k s i)*meanSq μ₀ s i +
  (signed k s j - amp μ₀ k s j)*meanSq μ₀ s j

def turn (μ₀ : Measure (Space 3)) (k : Fin 3) (s : ℝ) (i : Fin 3) :=
  spinCost μ₀ k s (Axial.timeX s) (Axial.r (Axial.timeX s)) (diffusivity μ₀ k*s) (1/2) i

def gap (μ₀ : Measure (Space 3)) (k : Fin 3) (s : ℝ) (i : Fin 3) :=
  missingCost μ₀ k s (Axial.timeX s) (Axial.r (Axial.timeX s)) (diffusivity μ₀ k*s) (1/2) i

def burn (μ₀ : Measure (Space 3)) (k : Fin 3) (s : ℝ) (i : Fin 3) :=
  2*prescribed μ₀ s i * (target μ₀ k s i - amp μ₀ k s i)^2

theorem due_eq (hn : Standard μ₀) (hs : 0 < s) (k i : Fin 3) :
    due μ₀ k s i = burn μ₀ k s i + turn μ₀ k s i + gap μ₀ k s i :=
  forcing_eq h3 hn hs k _ _ _ _ _ i

theorem hot_turn (hi : i ≠ k) (hj : j ≠ k) (he : i ≠ j)
    (μ₀ : Measure (Space 3)) (s : ℝ) :
    turn μ₀ k s k = edge μ₀ k s i k 1 + edge μ₀ k s j k 1 := by
  rw [turn,spinCost,triple hi hj he,q3]
  norm_num [edge,amp,signed,star,off,hi,hj,hi.symm,hj.symm]

theorem cold_turn (hi : i ≠ k) (hj : j ≠ k) (he : i ≠ j)
    (μ₀ : Measure (Space 3)) (s : ℝ) :
    turn μ₀ k s i = edge μ₀ k s k i 1 + edge μ₀ k s j i 0 := by
  rw [turn,spinCost,triple hi hj he,q3]
  norm_num [edge,amp,signed,star,off,hi,hj,hi.symm,he,he.symm]

theorem hot_gap (μ₀ : Measure (Space 3)) (k : Fin 3) (s : ℝ) :
    gap μ₀ k s k = 0 := by simp [gap,missingCost,Turn.missing,star]

theorem cold_gap (hi : i ≠ k) (hj : j ≠ k) (he : i ≠ j)
    (hn : Standard μ₀) (hs : 0 < s) :
    gap μ₀ k s i = Axial.r (Axial.timeX s) *
      (amp μ₀ k s i * (clockTemp μ₀ s i - clockTemp μ₀ s j) +
       (signed k s i - amp μ₀ k s i) * meanSq μ₀ s i) := by
  rw [gap,missingCost,triple hi hj he,q3,load_as h3 hn hs,temp_parts μ₀ s i]
  simp [Turn.missing,star,off,amp,signed,hi,hj,he]
  ring

theorem pair_gap (hi : i ≠ k) (hj : j ≠ k) (he : i ≠ j)
    (hn : Standard μ₀) (hs : 0 < s) :
    gap μ₀ k s i + gap μ₀ k s j = Axial.r (Axial.timeX s)*miss μ₀ k s i j := by
  rw [cold_gap hi hj he hn hs,cold_gap hj hi he.symm hn hs,miss]
  ring

#print axioms hot_turn
#print axioms cold_turn
#print axioms pair_gap

end Early

end Dual

end
end Landau.Sharp
