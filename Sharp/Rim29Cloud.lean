module
public import Sharp.Rim29Cap
public import Sharp.Flux29Payment
public import Sharp.Vista29Assembly
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Rim
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open Branch Stage Roll
open Flex (Mat)
open Trace29 (rotatedDiag rotatedFamily)
open scoped Matrix BigOperators
variable {μ : Measure (Space d)} {T r t h s : ℝ}
  {x z : Space d} {k : Fin d} {i n : ℕ} {A B : Mat d} {g : Grid T}
open Trace29 (pathHeatStep pathDriftStep physicalStepVariance rotatedPerturbation)
open BeamModel (beta)
variable {δ θ : ℝ} {a : Space d}
open Sway (Track)
open scoped MatrixOrder
variable {O : Fin g.size → Mat d}
open Vista (Strip travelTime loadAt mass rateCap spent price bill)
variable {m : Mesh d T} {v : ℝ} {ι : Type*} [Fintype ι] {J : Cloud ι d}

/-- Only the common cold prescription is used at parameter zero. -/
def center (m : Mesh d T) (k : Fin d) (x : Space d) (δ : ℝ) :=
  (track m k x δ 0).value k 0

theorem center_eq (m : Mesh d T) (k : Fin d) (x : Space d) (δ : ℝ) (a : Space d) :
    (track m k x δ a).value k 0 = center m k x δ := by
  have hc (i : Fin m.grid.size) : variance k m.grid δ a 0 i =
      variance k m.grid δ 0 0 i := by
    funext b
    simp [variance,physicalStepVariance]
  have he : (track m k x δ a).C 0 = (track m k x δ 0).C 0 := by
    funext j
    exact congrArg (fun v => (scale T^2)⁻¹ • rotatedFamily (axes m k j) v)
      (funext hc)
  rw [Sway.Track.value,he]
  rfl

def middle (J : Cloud ι d) (k : Fin d) (g : Grid T) :=
  ∑ i, J.p i * center (Flux.mesh J.start g) k (J.z i) (diffusivity J.start k)

def tracks (J : Cloud ι d) (k : Fin d) (a : Space d) (g : Grid T) (i : ι) :=
  track (Flux.mesh J.start g) k (J.z i) (diffusivity J.start k) a

theorem start_eq (J : Cloud ι d) (k : Fin d) (a : Space d) (g : Grid T) :
    Sway.average J.p (tracks J k a g) k 0 = middle J k g := by
  exact Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) (center_eq _ _ _ _ _)

theorem end_eq (hd : 2 ≤ d) (ht : 0 < T) (hg : Flux.increasing g)
    (hm : Match J.start k (diffusivity J.start k) a)
    (hp : ∀ i, Sway.Proper (tracks J k a g i).w ((tracks J k a g i).C 1)) :
    Sway.average J.p (tracks J k a g) k 1 = Flux.cost J k g := by
  refine Finset.sum_congr rfl fun i _ => congrArg (J.p i * ·) ?_
  rw [← Chime.restore_cost (scale_range ht).1 (hp i) k,tracks,recover hm hd hg ht]

theorem amplitude_sum (hs : Standard J.start)
    (hu : Strip d T (diffusivity J.start k) v) :
    ∑ i, J.p i * amplitude T k (J.z i) = mass (beta d) (travelTime T) v := by
  rw [← hu.motion_sum hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold amplitude Vista.travelTime Vista.loadAt
  ring

theorem charge_le (J : Cloud ι d) {G : ι → ℝ} {c : ℝ}
    (h : ∀ i, G i ≤ c) : ∑ i, J.p i*G i ≤ c := by
  refine (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (J.positive i).le).trans_eq ?_
  rw [← Finset.sum_mul,J.total,one_mul]

#print axioms start_eq
#print axioms end_eq
#print axioms amplitude_sum

end Rim
end
end Landau.Sharp
