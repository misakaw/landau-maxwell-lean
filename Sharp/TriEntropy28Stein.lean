module
public import Sharp.TriEntropy28Fees
public import Sharp.TriMoment28Stein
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

open TriMoment.Angular (Remainder budget jumps)

def spinVar (Q : ℝ) (N : ℕ) := budget (jumps Q N) N
def slack (C t : ℝ) (N : ℕ) := 2*C*Real.sqrt (2/N)*t

theorem Data.spin_range (h : Data p v t s l η) (hn : 0 < N) :
    spinVar (Rotation.root s) N ∈ Icc (0:ℝ) t := by
  have ht := Angular.budget_bound h.proper.band hn N
  rw [Arc.clock_end _ hn] at ht
  exact ⟨Angular.budget_nonneg _ _,ht.trans_eq h.time⟩

theorem slack_zero (C t : ℝ) : Tendsto (slack C t) atTop (𝓝 0) := by
  have hh : Tendsto (fun n : ℕ => (2:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [Real.sqrt_zero,mul_zero,zero_mul] using!
    (hh.sqrt.const_mul (2*C)).mul_const t

theorem rem_average {C : ℝ} {f g : Pattern N → ℝ → ℝ}
    (hf : ∀ σ, Remainder C (f σ) (g σ)) :
    Remainder C (fun x => TriMoment.uniform (fun σ => f σ x)) (fun x => TriMoment.uniform (fun σ => g σ x)) := by
  intro u v
  rw [← Rotation.uniform_sub,← Rotation.uniform_scale,← Rotation.uniform_sub]
  apply abs_le.mpr
  constructor
  · exact (Rotation.uniform_const N _).symm.le.trans
      (Rotation.uniform_mono (fun σ => (abs_le.mp (hf σ u v)).1))
  · exact (Rotation.uniform_mono (fun σ => (abs_le.mp (hf σ u v)).2)).trans_eq
      (Rotation.uniform_const N _)

def spinSample (Q : ℝ) (N : ℕ) (i : Draw N) := angle Q N (coin N i)

theorem Data.stein_avg (h : Data p v t s l η) (hn : 0 < N)
    {C : ℝ} (hc : 0 ≤ C) {f g : Pattern N → ℝ → ℝ} (hf : ∀ σ, Remainder C (f σ) (g σ)) :
    |avg N (fun i => spinSample (Rotation.root s) N i *
       f (plane N i) (spinSample (Rotation.root s) N i)) -
      spinVar (Rotation.root s) N *
        avg N (fun i => g (plane N i) (spinSample (Rotation.root s) N i))| ≤ slack C t N := by
  let Q := Rotation.root s
  unfold spinSample
  rw [avg_split N (fun τ σ => angle Q N τ * f σ (angle Q N τ)),
      avg_split N (fun τ σ => g σ (angle Q N τ))]
  simp only [Rotation.uniform_scale]
  exact ((rem_average hf).stein h.proper.band hn).trans
    (mul_le_mul_of_nonneg_left (h.spin_range hn).2 (by positivity))

#print axioms slack_zero
#print axioms Data.stein_avg

end TriEntropy
end
end Landau.Sharp
