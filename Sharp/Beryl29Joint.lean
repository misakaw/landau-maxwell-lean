module
public import Sharp.Beryl29Zero
public import Sharp.Beryl29Variance
public import Sharp.Beryl29Undo
public import Sharp.Pearl29Joint
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Beryl
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Vista (clock damp cap normFactor chartUnit price Strip)
variable {T t r s u v ξ δ : ℝ} {i : ℕ} {g : Grid T}
open Flex (Mat)
open Sway (Track changeCov changeVec)
open scoped Matrix MatrixOrder
variable {x z L : Space d} {k : Fin d} {Q : Mat d}
open Branch (Mesh)
open Rim (Orth orbit later)
open Trace29 (pathHeatStep pathDriftStep rotatedFamily physicalStepVariance)
variable {m : Mesh d T} {w : m.Words}
open Arch (amount time start output point spread subtract scaleAt)
variable {ι : Type*} [Fintype ι] {J : Cloud ι d} {M : Space d} {ε η : ℝ}
open scoped BigOperators
open Arch (raw units raw_upper raw_floor)
open Keel (low high)
variable {b : Fin d} {W B : ℝ}
open Glide (Packet)
variable {μ : Measure (Space d)} {G : ℕ → Grid T} {a : ℕ → ℝ}
open Vista (travelTime loadAt spreadAt coldAt)
open Vane (packet sequence)
variable {A D r H : ℝ}
open Roll (Draw turn cold coldAngle)
open Landau.Paper Landau.Paper.TwoBeamAudit

theorem small_comp (hg : Arch.Small T G) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Arch.Small T (G ∘ φ) :=
  ⟨fun n => hg.1 (φ n),fun _ he => hφ.eventually (hg.2 _ he)⟩

/-- This form allows extraction of a limiting distribution of cold
orientations. Each strictly positive input parameter tends to zero
along the refining meshes, without any coupling between the two rates. -/
def Limit (k : Fin d) (x : Space d) (T δ : ℝ) : Prop :=
  ∀ G : ℕ → Grid T, Arch.Small T G → ∀ a : ℕ → ℝ,
    (∀ n, a n ∈ Ioc 0 (scale T)) → Tendsto a atTop (𝓝 0) →
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ Nonempty (Pearl.Joint
      (sequence k x δ (G ∘ φ) (a ∘ φ)) (undo k x δ (G ∘ φ) (a ∘ φ)) k (variance T k x))

theorem Limit.initial (h : Limit k x T δ) (hc : Pearl.Method d)
    (hu : Strip d T δ v) : Initial k x T δ := by
  intro G hg a ha h₀ ε he
  by_contra hn
  obtain ⟨τ,hτ,hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  obtain ⟨φ,hφ,⟨H⟩⟩ := h (G ∘ τ) (small_comp hg hτ) (a ∘ τ) (fun i => ha (τ i)) (h₀.comp hτ)
  have hg' := small_comp (small_comp hg hτ) hφ
  have ha' : ∀ i, ((a ∘ τ) ∘ φ) i ∈ Ioc 0 (scale T) := fun i => ha (τ (φ i))
  have hd : 2 ≤ d := by have := hu.dim;omega
  have hn' := H.ordinary (Eventually.of_forall (basic hu hg' ha' k x))
  have hh := H.upper hd hc (Rim.amplitude_nn hd hu.time.le k x)
    (Vane.caps hu hg' ha' hn') hn' ε he
  obtain ⟨i,hi⟩ := hh.exists
  exact hbad (φ i) hi

theorem of_joint [NeZero d] (hd : 4 ≤ d) (hc : Pearl.Method d)
    (hi : ∀ k : Fin d, ∀ T δ v, Strip d T δ v → ∀ x, Limit k x T δ)
    (hp : ∀ k : Fin d, ∀ T δ v, Strip d T δ v → Keel.Corners k T δ) :
    allTimes d = (d:ℝ≥0∞)+1 :=
  of_labels hd (fun k T δ v hu x => (hi k T δ v hu x).initial hc hu) hp

#print axioms Limit.initial
#print axioms of_joint

end Beryl
end
end Landau.Sharp
