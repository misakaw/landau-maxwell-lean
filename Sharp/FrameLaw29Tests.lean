module
public import Sharp.FrameLaw29Eval
public import Sharp.Reference29Transfer
public import Sharp.Pearl29Prior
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
open Reference (coefficient plain biased)
open Vane (sequence)
open Beryl (undo)
open Landau.Velocity.Walk
variable {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω} {Y : Ω → Space d} {Z : Ω → ℝ}

/-- A fixed-coordinate problem on the sign words. The tilt is constant
over the whole mesh and no frame or vanishing parameter remains. -/
def Tests (k : Fin d) (x : Space d) (δ : ℝ) (G : ℕ → Grid T)
    (ν : Measure (Space d)) (π : Measure Ω) (Y : Ω → Space d) (Z : Ω → ℝ) : Prop :=
  ∀ ⦃n p⦄, Poly (d:=d) n p → ∃ F, Moment.Represents F p ∧
    Tendsto (fun m => plain k x δ (G m) F) atTop (𝓝 (∫ y, p y ∂ν)) ∧
    Tendsto (fun m => biased k x δ (G m) (fun _ => coefficient d T • x) F) atTop
      (𝓝 (∫ u, Z u*p (Y u) ∂π))

theorem Tests.comp (h : Tests k x δ G ν π Y Z) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Tests k x δ (G ∘ φ) ν π Y Z := by
  intro n p hp
  obtain ⟨F,hF,hp,hq⟩ := h hp
  exact ⟨F,hF,hp.comp hφ,hq.comp hφ⟩

theorem Tests.tracks (h : Tests k x δ G ν π Y Z)
    (hu : Vista.Strip d T δ v) (hg : March.Fine G)
    (ha : ∀ n, a n ∈ Ioc 0 (scale T)) (ht : Tendsto a atTop (𝓝 0))
    (hν : Chime.Moments ν) (c : ∀ n, Word (G n).size (Pair d)) :
    Tracks (fun n => conditional k x δ (a n) (G n) (c n)) (read hν) := by
  intro n p hp
  obtain ⟨F,hF,hp',_⟩ := h hp
  have he := (Reference.ordinary hu hg ha ht k x c hF).add
    (hp'.sub (tendsto_const_nhds (x:=∫ y, p y ∂ν)))
  simp only [sub_add_sub_cancel,sub_self,add_zero] at he
  exact he

theorem Tests.before (h : Tests k x δ G ν π Y Z)
    (hu : Vista.Strip d T δ v) (hg : March.Fine G)
    (ha : ∀ n, a n ∈ Ioc 0 (scale T)) (ht : Tendsto a atTop (𝓝 0))
    (hy : MeasurePreserving Y π ν) (hν : Chime.Moments ν) (hq : MemLp q 2 ν)
    (hz : MemLp Z 2 π) (hs : (∫ u, Z u*q (Y u) ∂π) ≤ 0) :
    Pearl.Before (sequence k x δ G a) (undo k x δ G a) ν q := by
  refine Pearl.before_of_sign hy hν hq hz hs ?_
  intro n p hp
  obtain ⟨F,hF,_,hp'⟩ := h hp
  simpa only [sub_add_cancel,zero_add] using (Reference.tilted hu hg ha ht k x hF).add hp'

#print axioms Tests.tracks
#print axioms Tests.before

end FrameLaw
end
end Landau.Sharp
