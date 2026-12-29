module
public import Sharp.TriEntropy28Cloud
public import Sharp.TriEntropy28Round
public import Sharp.TriPulse28Limit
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

/-- A time expansion for the true tagged law, uniform on bounded frequencies.
The test radius and starting label are arbitrary. -/
def TimeLaw :=
  ∀ (μ : Measure (Space 3)), Standard μ →
    ∀ T : ℝ, 0 < T → T ≤ 1/2 → ∀ X R, TriPulse.Euler μ X T R

def profile (p : ι → ℝ) (v : ι → Tag) (s l η : ℝ) (N : ℕ) :=
  ∑ i, p i * treeAction (Rotation.root s) (s*l) η N (v i)

theorem action_limit (hc : TimeLaw) (hs : s ∈ Ioc (0:ℝ) (77/1521))
    (ha : Admissible (Rotation.root s) δ η) (hμ : Standard μ)
    (hd : TriPulse.Aligned μ δ η) (z : Tag) :
    Tendsto (fun N => treeAction (Rotation.root s) δ η N z) atTop
      (𝓝 (deriv (Shift.dilation μ 0 (TriPulse.instant (Rotation.root s)) (z.launch s)) 1)) := by
  have ht := TriPulse.instant_pos ha.clock
  have ht' := TriPulse.instant_small hs
  simpa only [width_id hs] using
    TriPulse.action_of_euler ha hμ hd ht ht' (hc μ hμ _ ht ht') z

theorem profile_limit (hc : TimeLaw) (hA : Standard A.start) (ht : 0 < t)
    (hs : Boost.inside t (diffusivity A.start 0)) :
    Tendsto (profile A.p (fun i => identify (Pivot.scale t) (A.z i))
      (Pivot.scale t) (diffusivity A.start 0 / Pivot.scale t) (asym A.start))
      atTop (𝓝 (deriv (Shift.cloudEnergy A 0 t) 1)) := by
  have h := facing_data hA ht hs
  have ha := h.proper
  have hu := TriPulse.instant_small h.left
  rw [h.time] at hu
  have hm := mul_div_cancel₀ (diffusivity A.start 0) h.window.pos.ne'
  rw [hm] at ha
  have hh (i : ι) := (Shift.dilation_diff (by decide : 2 ≤ 3) hA ht hu 0 (A.z i)
    (show (0:ℝ) ≤ 1 by norm_num)).hasDerivAt
  have hd := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => (hh i).const_mul (A.p i))
  unfold Shift.cloudEnergy
  rw [hd.deriv]
  unfold profile
  apply tendsto_finsetSum
  intro i _
  apply Tendsto.const_mul
  have hi := action_limit hc h.left ha hA (aligned hA) (identify (Pivot.scale t) (A.z i))
  rw [h.time,launch_identify h.window.pos] at hi
  rw [hm]
  exact hi

/-- The comparison only needs arbitrarily small errors on compact positive
width intervals. The left endpoint is allowed to depend on the error. -/
def PathTest :=
  ∀ (m : ℕ), m ≤ 10 → ∀ (p : Fin m → ℝ) (v : Fin m → Tag) (t s l η : ℝ),
    Data p v t s l η → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N in atTop, Nonempty (Pivot.FinitePaths t s l (profile p v s l η N) ε)

theorem facing_of_paths (hc : TimeLaw) (hp : PathTest) : FacingTest := by
  intro m hm B T hB _ ht hs
  exact Pivot.limit_at_time (profile_limit hc hB ht hs)
    (hp m hm _ _ _ _ _ _ (facing_data hB ht hs)) ht hs

open Landau.Paper.TwoBeamAudit

theorem sharp_of_paths (hc : TimeLaw) (hp : PathTest) : Twin.bestConstant 3 = 4 :=
  sharp_of_facing (facing_of_paths hc hp)

#print axioms profile_limit
#print axioms sharp_of_paths

end TriEntropy
end
end Landau.Sharp
