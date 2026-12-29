module
public import Sharp.FrameLaw29Eval
public import Sharp.FrameLaw29Frames
public import Sharp.Pearl29Data
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace FrameLaw
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open March (Readout Grid)
open Flex (Mat)
open scoped Matrix BigOperators
variable {k : Fin d} {n m : ℕ} {p q : Space d → ℝ}
    {f g : Mat d → Space d → ℝ} {A : Mat d} {U V : Readout d}
    {T δ ξ v : ℝ} {G : ℕ → Grid T} {ν : Measure (Space d)}
open Branch (Word)
open Roll (Pair Sign)
open Observation (base hidden)
variable {x : Space d} {a : ℕ → ℝ} {S : ℕ → Readout d} {O : ℕ → Mat d}
variable {μ : Measure (Frame k)}
open Vane (sequence)
open Beryl (undo)

theorem Separated.integrable [IsFiniteMeasure μ] (hf : Separated f) (hν : Chime.Moments ν) :
    Integrable (fun p : Frame k × Space d => f (matrix p.1) p.2) (μ.prod ν) := by
  induction hf with
  | @pure b a n hb ha =>
    have hc : Continuous (fun O : Frame k => b (matrix O)) := hb.comp (continuous_matrix k)
    have hi : Integrable (fun O => b (matrix O)) μ :=
      integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)
    exact hi.mul_prod (hν ha)
  | add _ _ hf hg => exact hf.add hg

theorem Separated.transfer (hf : Separated f) (ho : Converges G μ)
    (H : ∀ n, Word (G n).size (Pair d) → Readout d)
    (hs : ∀ c : ∀ n, Word (G n).size (Pair d), Tracks (fun m => H m (c m)) U) :
    Tendsto (fun m => 𝔼 c, (H m c).eval (f (matrix (finalFrame k (G m) c)))) atTop
      (𝓝 (∫ O, U.eval (f (matrix O)) ∂μ)) := by
  let _ : Nonempty (Fin d) := ⟨k⟩
  refine Observation.average_difference
    (G:=fun n c => U.eval (f (matrix (finalFrame k (G n) c)))) ?_
      (ho _ ((hf.continuous_eval U).comp (continuous_matrix k)))
  intro c
  exact hf.difference (O:=fun n => matrix (finalFrame k (G n) (c n)))
    (fun _ => FrameLaw.fixed _) (hs c)

def rotated (p : Frame k × Space d) := matrix p.1 *ᵥ p.2

theorem mixed [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : Chime.Moments ν) (ho : Converges G μ) (x : Space d)
    (hs : ∀ c : ∀ n, Word (G n).size (Pair d),
      Tracks (fun m => conditional k x δ (a m) (G m) (c m)) (read hν)) :
    Pearl.Mixed (sequence k x δ G a) (undo k x δ G a) (μ.prod ν) rotated Prod.snd := by
  intro n p m q hp hq
  have hf := Separated.mismatch hp hq
  have ht := hf.transfer ho (fun n => conditional k x δ (a n) (G n)) hs
  simp only [Observation.mismatch_eq]
  rw [integral_prod (fun u : Frame k × Space d => (p (rotated u)-q u.2)^2)
    (hf.integrable (μ:=μ) hν)]
  exact ht

#print axioms Separated.integrable
#print axioms mixed

end FrameLaw
end
end Landau.Sharp
