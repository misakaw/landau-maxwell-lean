module
public import Sharp.Arc28AllTerms
public import Sharp.AngleMix28Bounds
public import Sharp.Arc28Plane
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

variable {N : ℕ}

theorem Sym.Pos.envelope {P : Sym} (hp : P.Pos) (Y : Point2) :
    HasGaussianEnvelope (P.normal Y) :=
  hp.normal_gaussianEnvelope Y hp.2 (le_max_left _ _) le_rfl (le_max_right _ _)

theorem regular_family (ha : a ∈ Ioc (0:ℝ) (3/25)) (hx : x ∈ Ioc (0:ℝ) (3/25))
    (hy : y ∈ Icc (0:ℝ) (3/5)) (hn : 0 < N) (l u : ℝ) :
    Bayes.Regular (weight N) (pathDensity N y a l u x)
      (pathScore N y a l u x) (pathTime N y a l u x) := by
  have hp := warp_proper ha hx hy hn
  exact ⟨path_positive ha hx hy hn l u, fun i => (hp.pos i).smooth _,
    fun i => (hp.pos i).envelope _, fun i => Fields.linear_score (warpedP N y a x i)
      (pathMean N a l u x i), fun _ => Fields.quadratic_speed _ _ _ _,
    fun i => (hp.pos i).gradient (pathMean N a l u x i)⟩

theorem integrable_terms (hy : y ∈ Icc (0:ℝ) (3/5)) (hn : 0 < N) :
    IntegrableTerms N y := by
  have hh (x : ℝ) (hx : x ∈ Ioo (0:ℝ) (3/25)) (l u : ℝ) :=
    (regular_family (Ioo_subset_Ioc_self hx) (Ioo_subset_Ioc_self hx) hy hn l u).terms
      (A:=pathDensity N y x l u) (B:=pathTime N y x l u) (C:=pathScore N y x l u)
      (x:=x) (cross N x) (crossDot N x)
  exact ⟨fun x hx l u => (hh x hx l u).1,fun x hx l u => (hh x hx l u).2.1,
    fun x hx l u => (hh x hx l u).2.2⟩

def LocalDomination : Prop :=
  ∀ y ∈ Ioc (0:ℝ) (3/5), ∀ N : ℕ, 0 < N → ∀ x ∈ Ioo (0:ℝ) (3/25), ∀ l u,
    Bayes.DominatedAt (weight N) (pathDensity N y x l u) (cross N x) (crossDot N x)
      (pathScore N y x l u) (pathTime N y x l u) x

theorem mixed_of_domination (hd : LocalDomination) (hy : y ∈ Ioc (0:ℝ) (3/5))
    (hn : 0 < N) (hx : x ∈ Ioo (0:ℝ) (3/25)) (l u : ℝ) :
    HasDerivAt (work N y x l u) (response N y x l u) x := by
  apply Bayes.differentiate _ _ (hd y hy N hn x hx l u)
  · filter_upwards [isOpen_Ioo.mem_nhds hx] with r hr
    exact regular_family (Ioo_subset_Ioc_self hx) (Ioo_subset_Ioc_self hr)
      (Ioc_subset_Icc_self hy) hn l u
  filter_upwards [isOpen_Ioo.mem_nhds hx] with r hr
  exact pointwise (Ioo_subset_Ioc_self hx) (Ioo_subset_Ioc_self hr)
    (Ioc_subset_Icc_self hy) hn l u

theorem calculus_of_domination (hd : LocalDomination) : FiniteCalculus := by
  intro y hy N hn
  have hy' := Ioc_subset_Icc_self hy
  exact ⟨⟨fun _ hx _ ha => entropy_line hy' hn hx ha,
    fun _ hx => mixed_of_domination hd hy hn hx⟩,integrable_terms hy' hn⟩

theorem planar_of_domination (hw : WeakLimit) (hd : LocalDomination) :
    Twin.bestConstant 2 = 3 :=
  planar_of_weak hw (calculus_of_domination hd)

#print axioms integrable_terms
#print axioms mixed_of_domination
#print axioms planar_of_domination

end Arc

end
end Landau.Sharp
