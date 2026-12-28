module
public import Sharp.Arc28Sharp
public import Sharp.Arc28OrderLaw
public import Sharp.Arc28Weak
public import Landau.EntropyFrame
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


open AngleMix

/-- Weak convergence is only needed in the frame whose first coordinate
is the selected axis. Each fixed initial point is admissible. -/
def WeakLimit : Prop :=
  ∀ r : ℝ, 0 < r → scale r < 3/25 → ∀ y ∈ Ioc (0:ℝ) (3/5), ∀ Y : Point2,
    ∀ φ : Point2 → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun n : ℕ => pairing (physicalMeasure (n+1) y (scale r) Y) φ)
        atTop (𝓝 (pairing (PlaneTilt.kernel 0 (scale r*y) Y r) φ))

theorem parameter_product (hx : x ∈ Ioc (0:ℝ) (3/25)) (hy : y ∈ Ioc (0:ℝ) (3/5)) :
    x*y ∈ Ioo (0:ℝ) 1 :=
  ⟨mul_pos hx.1 hy.1,(mul_le_mul hx.2 hy.2 hy.1.le (by norm_num)).trans_lt (by norm_num)⟩

theorem WeakLimit.corners (hw : WeakLimit) : CornerLimit := by
  intro r hr hx y hy j i hj l u
  have hs : scale r ∈ Ioc (0:ℝ) (3/25) := ⟨(scale_range hr).1,hx.le⟩
  have hd := parameter_product hs hy
  let ξ := PlaneTilt.kernel 0 (scale r*y) ![l,u]
  have hp : IsProbabilityMeasure (ξ r) := (physical_linear 0 hd ![l,u]).prob r hr.le
  obtain ⟨hf,he,_,ht⟩ :=
    entropy_of_weak (ρ:=ξ r) hs (Ioc_subset_Icc_self hy) ![l,u] (hw r hr hx y hy _)
  have hh := Similarity.entropy_eq (P:=chart hj) (ν:=ξ) (t:=r) rfl hf he
  have hm : (chart hj).path 1 ξ r = PlaneTilt.kernel j (scale r*y) (l • e j+u • e i) r := by
    rw [kernel_order hj hd hr.le,Similarity.path,one_mul]
  rw [entropyAt,hm] at hh
  rw [entropyAt,hh]
  exact ht

theorem planar_of_weak (hw : WeakLimit) (hf : FiniteCalculus) : Twin.bestConstant 2 = 3 :=
  planar_of_limits hw.corners hf

#print axioms WeakLimit.corners
#print axioms planar_of_weak

end Arc

end
end Landau.Sharp
