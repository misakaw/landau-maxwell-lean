module
public import Sharp.LatticeFlow29Nodes
public import Sharp.LatticeFlow29Motion
public import Sharp.Loom29Map
public import Sharp.March29Trajectory
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace LatticeFlow

variable {Ω ι σ : Type} {f g h : Ω → ℝ} {t : ℝ}
variable [Fintype ι] [Fintype σ] {Y : Motion Ω σ} {x : ι → Ω}
  {V : Submodule ℝ (Ω → ℝ)} {W : ℝ → ι → ℝ} {x₀ : Ω}

theorem Generates.linear {F G : ι → Ω → ℝ} (w : ι → ℝ)
    (h : ∀ i, Generates Y t (F i) (G i)) :
    Generates Y t (fun y => ∑ i, w i*F i y) (fun y => ∑ i, w i*G i y) := by
  intro z
  choose a b h₁ h₂ using fun i => h i z
  refine ⟨_,_,Coeff.sum Finset.univ fun i => (h₁ i).scale (w i),?_⟩
  simp only [Finset.mul_sum,← h₂]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem interpolated {A : ι → V} {B : ι → Ω → ℝ}
    (hi : Interpolates V x A) (hg : ∀ i, Generates Y t (A i).val (B i))
    (hf : f ∈ V) (h : Generates Y t f g) (y : Ω) : ∑ i, B i y*f (x i) = g y := by
  have hl := Generates.linear (fun i => f (x i)) hg
  have he : (fun z => ∑ i, f (x i)*(A i).val z) = f := by
    funext z
    rw [← hi hf z]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [he] at hl
  rw [← hl.unique h]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

def avg (x : ι → Ω) (W : ℝ → ι → ℝ) (t : ℝ) (f : Ω → ℝ) :=
  ∑ i, W t i * f (x i)

/-- A signed representation for a finite system of moment equations. -/
structure Law (V : Submodule ℝ (Ω → ℝ)) (Y : Motion Ω σ) (x₀ : Ω)
    (x : ι → Ω) (W : ℝ → ι → ℝ) : Prop where
  start : ∀ ⦃f⦄, f ∈ V → avg x W 0 f = f x₀
  path : Continuous W
  rate : ∀ t ∈ Icc (0:ℝ) 1, ∃ v : ι → ℝ,
    HasDerivAt W v t ∧ ∀ ⦃f g⦄, f ∈ V → Generates Y t f g → ∑ i, v i*f (x i) = avg x W t g

theorem law [FiniteDimensional ℝ V] (h : V ≤ smooth Y) (x₀ : Ω) :
    ∃ (κ : Type) (_ : Fintype κ) (points : κ → Ω) (weights : ℝ → κ → ℝ),
      Law V Y x₀ points weights := by
  obtain ⟨κ,_,y,A,ha⟩ := nodes V
  choose B hc hg using fun i =>
    (show Regular Y (A i).val from h (A i).property).generator
  let M : ℝ → Loom.Table κ := fun s i j => B i s (y j)
  have hm : ContinuousOn M (Icc 0 1) :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => hc i (y j)
  let N := fun s => Loom.action (M s)
  let p : κ → ℝ := fun i => (A i).val x₀
  let w := March.trajectory N p
  obtain ⟨hw,h₀,hd⟩ := March.trajectory_spec (Loom.action.continuous.comp_continuousOn hm) p
  refine ⟨κ,inferInstance,y,w,?_,hw,?_⟩
  · intro f hf
    change w 0 = p at h₀
    rw [avg,h₀]
    exact ha hf _
  intro s hs
  refine ⟨_,hd s hs,?_⟩
  intro f g hf hk
  rw [Function.comp_apply,Loom.action_eq]
  simp only [Loom.applyTo,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hi := interpolated ha (fun i => hg i s hs) hf hk (y j)
  change ∑ i, M s i j*w s j*f (y i) = w s j*g (y j)
  rw [← hi,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by dsimp [M]; ring

#print axioms law

end LatticeFlow
end
end Landau.Sharp
