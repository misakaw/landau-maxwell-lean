module
public import Sharp.FrameLaw29Images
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

theorem axis_column (O : Frame k) (i : Fin d) : matrix O i k = e k i := by
  have he := congrFun (fixed O).axis i
  simpa [Matrix.mulVec,dotProduct,e] using he

theorem along (O : Frame k) (hp : Poly n p) :
    D k (fun x => p (matrix O *ᵥ x)) = fun x => D k p (matrix O *ᵥ x) := by
  have he := Moment.affine_D 0 (matrix O) hp k
  simp only [Moment.affine,zero_add,axis_column] at he
  simpa [e] using he

theorem fixed_parts (hs : Pearl.Score ν k q) (O : Frame k) (hp : Poly n p) :
    (∫ x, q x*p (matrix O *ᵥ x) ∂ν) = -(∫ x, D k p (matrix O *ᵥ x) ∂ν) := by
  have he := hs.parts (Pearl.linear (matrix O) hp)
  rwa [along O hp] at he

theorem parts [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : Chime.Moments ν) (hs : Pearl.Score ν k q) :
    Pearl.FineScore (μ.prod ν) rotated (q ∘ Prod.snd) k := by
  intro n p hp
  have hi := (hs.mem.comp_measurePreserving (right μ ν)).integrable_mul
    ((Lyre.poly_lp (moments hν) hp).comp_measurePreserving (left μ ν))
  have hj := (Separated.rotated (hp.dx k)).integrable (μ:=μ) hν
  rw [integral_prod (fun u : Frame k × Space d => (q ∘ Prod.snd) u*p (rotated u)) hi,
    integral_prod (fun u : Frame k × Space d => D k p (rotated u)) hj,← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun O => fixed_parts hs O hp)

#print axioms along
#print axioms parts

end FrameLaw
end
end Landau.Sharp
