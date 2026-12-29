module
public import Sharp.TriEntropy28UseTaylor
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

open scoped MatrixOrder
variable {a b c d : ℝ}

variable {K α β : ℝ}
open TriMoment.Angular (Remainder)

/-- Both applications have the same mean and the same independent
Gaussian covariance. Only the angular speed of the test need differ. -/
theorem Band.freeze (h : Band a u l) (w : Tag) (hn : 0 < N) (Q : ℝ)
    (hk : TaylorAt (ceiling a w) K) (hα : α ∈ Icc (0:ℝ) 1) (hβ : β ∈ Icc (0:ℝ) 1)
    (H J : Pattern N → Point3) (V W : Draw N → Point3)
    (hh : ∀ σ, VecCap (rangeBound a w) (H σ))
    (hj : ∀ σ, VecCap (rangeBound a w) (J σ))
    (hv : ∀ i, V i = crossTest (H (plane N i)) (J (plane N i)) (rolling Q N α (coin N i)))
    (hw : ∀ i, W i = rotateTest (H (plane N i)) (J (plane N i)) (rolling Q N α (coin N i))) :
    let q := Rotation.root u
    let F := rolling Q N β
    Frozen K α β Q N (commonCov q l N) (origin q w F) V (vect q w.perp F) W := by
  let q := Rotation.root u
  let F := rolling Q N β
  let obs := observation (chance N) (commonCov q l N) (origin q w F)
  refine ⟨fun σ => angularProbe (Q1 q l N σ) (w.a • axialMean q N σ)
      (leg q w σ) (leg q w.perp σ) (H σ) (J σ) obs α β,
    fun σ => angularSlope (Q1 q l N σ) (w.a • axialMean q N σ)
      (leg q w σ) (leg q w.perp σ) (H σ) (J σ) obs α β,
    fun σ => h.test w hn hk hα hβ F σ _ _ (hh σ) (hj σ),?_,?_⟩
  · intro i
    rw [hv i,origin_cos]
    rfl
  · intro i
    rw [hv i,hw i,origin_cos,vect_sin]
    rfl

theorem advance_eq (s Q u : ℝ) (N : ℕ) :
    advancing s Q N u = rolling Q N (u/s) := by
  funext τ
  rw [advancing,rolling,shiftRate]
  ring

theorem Band.hot_test (h : Band a u l) (w : Tag) (hn : 0 < N) (hs : u ≤ s)
    (hk : TaylorAt (ceiling a w) K) : AxialFrozen K s l u N w := by
  have hs' := h.pos.trans_le hs
  have hx : u/s ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg h.pos.le hs'.le,(div_le_one hs').mpr hs⟩
  dsimp only [AxialFrozen]
  rw [advance_eq]
  refine h.freeze w hn (Rotation.root s) hk hx hx
    (fun σ => pick (leg (Rotation.root u) w σ))
    (fun σ => pick (leg (Rotation.root u) w.perp σ)) _ _
    (fun σ => (h.leg_cap hn w σ).pick) ?_ ?_ ?_
  · intro σ
    have hc := h.leg_cap hn w.perp σ
    rw [bound_perp] at hc
    exact hc.pick
  · intro i
    rw [← pick_sin,← vect_sin]
    rfl
  · intro i
    rw [← pick_cos,← vect_cos]
    rfl

theorem Band.cold_test (h : Band a s l) (w : Tag) (hn : 0 < N)
    (hk : TaylorAt (ceiling a w) K) (hz : z ∈ Icc (0:ℝ) 1) :
    TurnFrozen K s l N w z := by
  let q := Rotation.root s
  have hc := h.seed_cap w.perp
  rw [bound_perp] at hc
  have hr := h.freeze w hn q hk hz (right_mem_Icc.mpr zero_le_one)
    (fun _ => seed q w) (fun _ => seed q w.perp)
    (sweep q w.perp (rolling q N z)) (sweep q w (rolling q N z))
    (fun _ => h.seed_cap w) (fun _ => hc)
    (sweep_sin q w (rolling q N z)) (sweep_cos q w (rolling q N z))
  dsimp only at hr
  rw [rolling_last] at hr
  exact hr

#print axioms Band.hot_test
#print axioms Band.cold_test

end TriEntropy
end
end Landau.Sharp
