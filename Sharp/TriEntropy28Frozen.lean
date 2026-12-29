module
public import Sharp.TriEntropy28Stein
public import Sharp.TriEntropy28Probe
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

variable {K α β : ℝ} {B : Draw N → TriGauss.Mat} {Y H V W : Draw N → Point3}
open TriMoment.Angular (Remainder)

def sampled {E : Type} (Q : ℝ) (N : ℕ) (f : Pattern N → ℝ → E) : Draw N → E :=
  fun i => f (plane N i) (spinSample Q N i)

def withAngle (Q : ℝ) (N : ℕ) (H : Draw N → Point3) : Draw N → Point3 :=
  fun i => spinSample Q N i • H i

/-- The observation function is fixed at its actual mixture value while the
auxiliary angular argument varies in one component. -/
def Frozen (K α β Q : ℝ) (N : ℕ) (B : Draw N → TriGauss.Mat)
    (Y H V W : Draw N → Point3) :=
  ∃ (f g : Pattern N → ℝ → ℝ), (∀ σ, Remainder K (f σ) (g σ)) ∧
    (∀ i, sampled Q N f i =
      probe (B i) (Y i) (H i) (observation (chance N) B Y)) ∧
    (∀ i, sampled Q N g i =
      β*response (B i) (Y i) (H i) (V i) (observation (chance N) B Y) -
      α*probe (B i) (Y i) (W i) (observation (chance N) B Y))

theorem Frozen.direct (h : Proper (chance N) B)
    {f : Pattern N → ℝ → ℝ}
    (hf : ∀ i, sampled Q N f i =
      probe (B i) (Y i) (H i) (observation (chance N) B Y)) :
    action (chance N) B Y (withAngle Q N H) =
      avg N (fun i => spinSample Q N i * f (plane N i) (spinSample Q N i)) := by
  rw [h.action_eq,Rotation.avg]
  refine Finset.sum_congr rfl fun i _ => congrArg (chance N i * ·) ?_
  rw [withAngle,probe_scale,← hf]
  rfl

theorem Frozen.derivative (h : Proper (chance N) B)
    {g : Pattern N → ℝ → ℝ}
    (hg : ∀ i, sampled Q N g i =
      β*response (B i) (Y i) (H i) (V i) (observation (chance N) B Y) -
      α*probe (B i) (Y i) (W i) (observation (chance N) B Y)) :
    β*bias (chance N) B Y H V - α*action (chance N) B Y W =
      avg N (fun i => g (plane N i) (spinSample Q N i)) := by
  rw [h.bias_eq,h.action_eq,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,Rotation.avg]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := hg i
  unfold sampled at he
  rw [he]
  ring

theorem Data.frozen (d : Data p v t s l η) (hn : 0 < N) (hk : 0 ≤ K)
    (h : Proper (chance N) B) (hf : Frozen K α β (Rotation.root s) N B Y H V W) :
    |action (chance N) B Y (withAngle (Rotation.root s) N H) -
      spinVar (Rotation.root s) N *
        (β*bias (chance N) B Y H V - α*action (chance N) B Y W)| ≤ slack K t N := by
  obtain ⟨f,g,hr,hf,hg⟩ := hf
  rw [Frozen.direct h hf,Frozen.derivative h hg]
  exact d.stein_avg hn hk hr

#print axioms Data.frozen

end TriEntropy
end
end Landau.Sharp
