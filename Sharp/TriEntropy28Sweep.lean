module
public import Sharp.TriEntropy28Spin
public import Sharp.TriEntropy28Harmonic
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

variable {C : Fin n → TriGauss.Mat}

theorem Proper.probe_add (h : Proper w C) (Y : Fin n → Point3) (H J : Point3) (i : Fin n) :
    probe (C i) (Y i) (H+J) (observation w C Y) =
      probe (C i) (Y i) H (observation w C Y) + probe (C i) (Y i) J (observation w C Y) := by
  refine (((h.probe_mean Y H i).add (h.probe_mean Y J i)).congr
    (g:=fun X => kernel C Y i X * dot3 (H+J) (observation w C Y X)) ?_).value
  intro X
  simp only [dot3,Pi.add_apply,add_mul,Finset.sum_add_distrib,mul_add]

theorem Proper.probe_turn (h : Proper w C) (Y : Fin n → Point3) (H J : Point3)
    (i : Fin n) {f : ℝ → ℝ} {k : ℝ} (hf : HasDerivAt f k z) :
    HasDerivAt (fun a => probe (C i) (Y i) (rotateTest H J (f a)) (observation w C Y))
      (probe (C i) (Y i) (k • crossTest H J (f z)) (observation w C Y)) z := by
  simp only [rotateTest,crossTest,h.probe_add,probe_scale]
  exact ((hf.cos.mul_const _).add (hf.sin.mul_const _)).congr_deriv (by ring)

theorem sweep_probe (h : Proper (chance N) (commonCov q l N)) (Y : Draw N → Point3)
    (v : Tag) (z : ℝ) (i : Draw N) :
    HasDerivAt (fun a => probe (commonCov q l N i) (Y i) (sweep q v (rolling q N a) i)
        (observation (chance N) (commonCov q l N) Y))
      (probe (commonCov q l N i) (Y i)
        (withAngle q N (sweep q v.perp (rolling q N z)) i)
        (observation (chance N) (commonCov q l N) Y)) z := by
  simp only [withAngle,spinSample]
  rw [sweep_sin]
  simp only [sweep_cos]
  exact h.probe_turn Y _ _ i (speed_rolling q z N (coin N i))

theorem sweep_deriv (h : Proper (chance N) (commonCov q l N)) (v : Tag) (z : ℝ) :
    HasDerivAt (sweepAction q l N v) (turnRate q l N v z) z := by
  change HasDerivAt (fun a => action _ _ _ (sweep q v (rolling q N a))) _ z
  simp only [turnRate,h.action_eq]
  exact HasDerivAt.fun_sum (u:=Finset.univ) fun i _ =>
    (sweep_probe h _ v z i).const_mul (chance N i)

theorem Data.turn_deriv (h : Data p v t s l η) (hn : 0 < N) (z : ℝ) :
    HasDerivAt (turn p v s l N)
      (spinVar (Rotation.root s) N *
        ((∑ i, p i * turnBias (Rotation.root s) l N (v i) z) - z*turn p v s l N z) +
        ∑ i, p i * turnError (Rotation.root s) l N (v i) z) z := by
  have hd := HasDerivAt.fun_sum (u:=Finset.univ) fun i _ =>
    (sweep_deriv (common_proper h.left hn h.factor) (v i) z).const_mul (p i)
  apply hd.congr_deriv
  simp only [turn,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by unfold turnError; ring

#print axioms sweep_deriv
#print axioms Data.turn_deriv

end TriEntropy
end
end Landau.Sharp
