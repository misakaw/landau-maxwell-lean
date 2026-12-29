module
public import Sharp.Beryl29Bill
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
theorem run_same {N : ℕ} {Ω : Type} (X : Branch.Node d) (w : Branch.Word N Ω)
    (p q : ℕ → Ω → Branch.Node d → Branch.Node d)
    (h : ∀ i u (a b : Branch.Node d), a.2 = b.2 → (p i u a).2 = (q i u b).2) (i : ℕ) :
    (Branch.run X p w i).2 = (Branch.run X q w i).2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    by_cases ha : i < N
    · rw [Branch.succ _ _ _ ha, Branch.succ _ _ _ ha]
      exact h _ _ _ _ ih
    · simpa only [Branch.run,dite_eq_right ha] using ih

/-- For the signed part of the motion the heat input has no effect, even
before we take expectations. -/
theorem motion_eq (k : Fin d) (x : Space d) (g : Grid T) (z : ℕ → Space d)
    (w : (Keel.skeleton d g).Words) (i : ℕ) :
    ((⟨g,z⟩ : Mesh d T).path k x w i).2 =
    ((Keel.skeleton d g).path k x w i).2 := by
  refine run_same (Branch.beginAt x) w ((⟨g,z⟩ : Mesh d T).update k x)
    ((Keel.skeleton d g).update k x) ?_ i
  exact fun j u _ _ he => congrArg (· + Roll.stepSignal k x (g.dt j) u.2) he

theorem track_value (k : Fin d) (x : Space d) (g : Grid T) (z : ℕ → Space d)
    (δ ξ : ℝ) (M : Space d) :
    (Arch.track (⟨g,z⟩ : Mesh d T) k x δ M).value k ξ =
    (packet (Keel.skeleton d g) k x δ ξ).cost k := by
  let A := packet (Keel.skeleton d g) k x δ ξ
  apply congrArg (fun H => Sway.action A.w A.Q A.Y (Sway.aim k H))
    (show (Arch.track (⟨g,z⟩ : Mesh d T) k x δ M).H = A.H from ?_)
  exact funext fun i => congrArg (· / scale T)
    (motion_eq k x g z (Branch.enumerate (Keel.skeleton d g).Words i) g.size)

theorem paths_value (J : Cloud ι d) (k : Fin d) (g : Grid T) (M : Space d)
    (j : ι) (ξ : ℝ) :
    (Arch.paths J k g M j).value k ξ =
    (packet (Keel.skeleton d g) k (J.z j) (diffusivity J.start k) ξ).cost k :=
  track_value k (J.z j) g (Flux.mesh J.start g).heat _ ξ M

#print axioms motion_eq
#print axioms paths_value

end Beryl
end
end Landau.Sharp
