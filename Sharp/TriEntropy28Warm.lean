module
public import Sharp.TriEntropy28Angles
public import Sharp.TriEntropy28Join
public import Sharp.TriEntropy28Initial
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

def loss (l c : ℝ) :=
  Real.sqrt (341/500*(l*c)) + Real.sqrt ((17/10*(l*c))*(69/50*l))

def allowance (t s l u : ℝ) :=
  loss l (discrepancy t s u) + Real.sqrt (44/25*(8*(u*l)))

theorem allowance_zero (t s l : ℝ) :
    Tendsto (allowance t s l) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hd := discrepancy_zero t s
  have hi : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
    Filter.tendsto_id.mono_left nhdsWithin_le_nhds
  have ha := ((hd.const_mul l).const_mul (341/500)).sqrt
  have hb := (((hd.const_mul l).const_mul (17/10)).mul_const (69/50*l)).sqrt
  have hc := (((hi.mul_const l).const_mul 8).const_mul (44/25)).sqrt
  simpa only [mul_zero,zero_mul,Real.sqrt_zero,zero_add]
    using! (ha.add hb).add hc

def JointControl (l c : ℝ) (f : ℝ → ℝ) (z : ℝ) : Prop :=
  ∃ a b, HasDerivAt f (a+b) z ∧
    (2*a)^2 ≤ 341/500*(l*c) ∧
    b^2 ≤ (17/10*(l*c))*(69/50*l)

theorem joint_diff {f : ℝ → ℝ} {c : ℝ}
    (hd : ∀ z ∈ Icc (0:ℝ) 1, JointControl l c f z) :
    f 1 ≤ f 0 + loss l c := by
  have hc : ContinuousOn f (Icc 0 1) := by
    intro z hz
    obtain ⟨_,_,h,_,_⟩ := hd z hz
    exact h.continuousAt.continuousWithinAt
  rw [add_comm,← sub_le_iff_le_add]
  refine Pivot.on_unit (f:=fun u => f u-f 0) (by unfold loss; positivity) (by simp)
    (hc.sub continuousOn_const) ?_
  intro z hz
  obtain ⟨a,b,h,ha,hb⟩ := hd z (Ico_subset_Icc_self hz)
  refine ⟨_,h.sub_const _,fun _ => add_le_add ?_ (Real.le_sqrt_of_sq_le hb)⟩
  exact Real.le_sqrt_of_sq_le (by linarith only [ha,sq_nonneg a])

def HasStart (p : ι → ℝ) (v : ι → Tag) (t s l : ℝ) : Prop :=
  ∀ u ∈ Ioc (0:ℝ) s, ∀ N : ℕ, Ready (Rotation.root u) N →
    (2*side p v u l N)^2 ≤ 44/25*(8*(u*l)) ∧
    ∀ z ∈ Icc (0:ℝ) 1, JointControl l (discrepancy t s u) (joint p v s l N u) z

theorem Data.first_axial (h : Data p v t s l η) (hw : HasStart p v t s l)
    (hu : u ∈ Ioc (0:ℝ) s) (hr : Ready (Rotation.root u) N) :
    axial p v s l N u ≤ profile p v u l 0 N + allowance t s l u := by
  obtain ⟨ha,hb⟩ := hw u hu N hr
  have hc := joint_diff hb
  rw [joint_last_eq] at hc
  have hd : -side p v u l N ≤ Real.sqrt (44/25*(8*(u*l))) :=
    Real.le_sqrt_of_sq_le (by linarith only [ha,sq_nonneg (side p v u l N)])
  rw [h.joint_start hu hr.pos,allowance]
  linarith only [hc,hd]

theorem Data.small_start (hc : TimeLaw) (h : Data p v t s l η)
    (hw : HasStart p v t s l) (he : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ Ioc 0 s ∧
      ∀ᶠ N in atTop, axial p v s l N a ≤ ε := by
  filter_upwards [h.initial hc (half_pos he),
    (allowance_zero t s l).eventually (gt_mem_nhds (half_pos he)),
    Ioc_mem_nhdsGT h.window.pos] with a hi ha hu
  refine ⟨hu,?_⟩
  filter_upwards [hi,ready_interval hu.1 h.small] with M hm hr
  refine (h.first_axial hw hu (hr a (left_mem_Icc.mpr hu.2))).trans ?_
  linarith only [hm,ha]

#print axioms joint_diff
#print axioms Data.small_start

end TriEntropy
end
end Landau.Sharp
