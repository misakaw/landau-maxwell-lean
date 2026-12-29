module
public import Sharp.TriEntropy28Probe
public import Sharp.TriEntropy28Motion
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriEntropy
open TriBayes TriGauss AngleMix

variable {n : ℕ} {w : Fin n → ℝ}

open Landau.Dynamics Landau.Velocity.Atom Landau.Velocity.Walk
open Landau.Angular Landau.Sharp.Dual Landau.Sharp.Dual.Prompt
open TriMoment TriMoment.Rotation
variable {ι : Type} [Fintype ι] {A : Cloud ι 3} {μ : Measure (Space 3)}
variable {s t l δ η : ℝ}

variable {p : ι → ℝ} {v : ι → Tag} {u ε : ℝ}

open TriMoment.Angular (angle)
variable {N : ℕ} {z q Q : ℝ}

def rotateTest (H J : Point3) (a : ℝ) := Real.cos a • H + Real.sin a • J
def crossTest (H J : Point3) (a : ℝ) := (-Real.sin a) • H + Real.cos a • J

def seed (q : ℝ) (v : Tag) := q^3 • label v.p v.r
def leg (q : ℝ) (v : Tag) (σ : Pattern N) := ray q N v.p v.r σ
def pick (H : Point3) : Point3 := ![H 0,0,0]

theorem sweep_cos (q : ℝ) (v : Tag) (F : Rotation.Phase N) (i : Draw N) :
    sweep q v F i = rotateTest (seed q v) (seed q v.perp) (F (coin N i)) := by
  rw [sweep,twist_eq]
  funext j
  fin_cases j <;> simp [seed,rotateTest,Tag.perp,label,turnX,turnY] <;> ring

theorem sweep_sin (q : ℝ) (v : Tag) (F : Rotation.Phase N) (i : Draw N) :
    sweep q v.perp F i = crossTest (seed q v) (seed q v.perp) (F (coin N i)) := by
  rw [sweep,twist_eq]
  funext j
  fin_cases j <;> simp [seed,crossTest,Tag.perp,label,turnX,turnY] <;> ring

theorem vect_cos (q : ℝ) (v : Tag) (F : Rotation.Phase N) (i : Draw N) :
    vect q v F i = rotateTest (leg q v (plane N i)) (leg q v.perp (plane N i))
      (F (coin N i)) := by
  funext j
  simp only [vect,leg,rotateTest,Tag.perp,turned,ray,combine,turnX,turnY,
    Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

theorem vect_sin (q : ℝ) (v : Tag) (F : Rotation.Phase N) (i : Draw N) :
    vect q v.perp F i = crossTest (leg q v (plane N i)) (leg q v.perp (plane N i))
      (F (coin N i)) := by
  funext j
  simp only [vect,leg,crossTest,Tag.perp,turned,ray,combine,turnX,turnY,
    Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

theorem pick_cos (H J : Point3) (a : ℝ) :
    pick (rotateTest H J a) = rotateTest (pick H) (pick J) a := by
  funext j
  fin_cases j <;> simp [pick,rotateTest]

theorem pick_sin (H J : Point3) (a : ℝ) :
    pick (crossTest H J a) = crossTest (pick H) (pick J) a := by
  funext j
  fin_cases j <;> simp [pick,crossTest]

theorem origin_cos (q : ℝ) (v : Tag) (F : Rotation.Phase N) (i : Draw N) :
    origin q v F i = v.a • axialMean q N (plane N i) +
      rotateTest (leg q v (plane N i)) (leg q v.perp (plane N i)) (F (coin N i)) :=
  congrArg ((v.a • axialMean q N (plane N i)) + ·) (vect_cos q v F i)

#print axioms origin_cos
#print axioms vect_sin
#print axioms sweep_sin

end TriEntropy
end
end Landau.Sharp
