module
public import Sharp.TriEntropy28Frozen
public import Sharp.TriEntropy28Direct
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

def axialBias (q l : ℝ) (v : Tag) (F : Rotation.Phase N) :=
  bias (chance N) (commonCov q l N) (origin q v F)
    (hotOnly (vect q v.perp F)) (vect q v.perp F)

def turnBias (q l : ℝ) (N : ℕ) (v : Tag) (z : ℝ) :=
  bias (chance N) (commonCov q l N) (origin q v (angle q N))
    (sweep q v.perp (rolling q N z)) (vect q v.perp (angle q N))

def turnRate (q l : ℝ) (N : ℕ) (v : Tag) (z : ℝ) :=
  action (chance N) (commonCov q l N) (origin q v (angle q N))
    (withAngle q N (sweep q v.perp (rolling q N z)))

def axialError (q s Q l u : ℝ) (N : ℕ) (v : Tag) :=
  let F := advancing s Q N u
  spinning q l v F (shiftRate s Q N) -
    (spinVar Q N*u/s^2)*(axialBias q l v F-hotAction q l v F)

def turnError (q l : ℝ) (N : ℕ) (v : Tag) (z : ℝ) :=
  turnRate q l N v z - spinVar q N*(turnBias q l N v z-z*sweepAction q l N v z)

def AxialFrozen (K s l u : ℝ) (N : ℕ) (v : Tag) :=
  let q := Rotation.root u
  let Q := Rotation.root s
  let F := advancing s Q N u
  Frozen K (u/s) (u/s) Q N (commonCov q l N) (origin q v F)
    (hotOnly (vect q v.perp F)) (vect q v.perp F) (hotOnly (vect q v F))

def TurnFrozen (K s l : ℝ) (N : ℕ) (v : Tag) (z : ℝ) :=
  let q := Rotation.root s
  Frozen K z 1 q N (commonCov q l N) (origin q v (angle q N))
    (sweep q v.perp (rolling q N z)) (vect q v.perp (angle q N)) (sweep q v (rolling q N z))

theorem hot_angular (q s Q : ℝ) (v : Tag) (F : Rotation.Phase N) :
    hotOnly (angularStep q v F (shiftRate s Q N)) =
      s⁻¹ • withAngle Q N (hotOnly (vect q v.perp F)) := by
  funext i j
  fin_cases j <;> simp [hotOnly,angularStep,shiftRate,withAngle,spinSample]
  ring

theorem axialError_eq (h : Proper (chance N) (commonCov q l N))
    (s Q u : ℝ) (v : Tag) :
    axialError q s Q l u N v =
      let F := advancing s Q N u
      (action (chance N) (commonCov q l N) (origin q v F)
        (withAngle Q N (hotOnly (vect q v.perp F))) -
      spinVar Q N*((u/s)*axialBias q l v F-(u/s)*hotAction q l v F))/s := by
  dsimp only [axialError,spinning]
  rw [hot_angular,h.action_scale]
  ring

theorem Data.axial_slack (h : Data p v t s l η) (hu : u ∈ Ioc (0:ℝ) s)
    (hn : 0 < N) (hk : 0 ≤ K) (w : Tag) (hf : AxialFrozen K s l u N w) :
    |axialError (Rotation.root u) s (Rotation.root s) l u N w| ≤ slack K t N/s := by
  have hc := common_proper (h.interval hu) hn h.factor
  rw [axialError_eq hc,abs_div,abs_of_pos h.window.pos]
  exact div_le_div_of_nonneg_right (h.frozen hn hk hc hf) h.window.pos.le

theorem Data.turn_slack (h : Data p v t s l η) (hn : 0 < N) (hk : 0 ≤ K)
    (w : Tag) (hf : TurnFrozen K s l N w z) :
    |turnError (Rotation.root s) l N w z| ≤ slack K t N := by
  have hb := h.frozen hn hk (common_proper h.left hn h.factor) hf
  rw [one_mul] at hb
  exact hb

#print axioms Data.axial_slack
#print axioms Data.turn_slack

end TriEntropy
end
end Landau.Sharp
