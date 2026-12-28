module
public import Sharp.Arc28Scale
public import Sharp.Arc28Integrand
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

namespace Bayes

variable {n : ℕ} {w : Fin n → ℝ} {R T : Fin n → Point2 → ℝ} {S : Fin n → Point2 → Point2}

variable {N : ℕ} {δ C K : ℝ}

theorem path_bound (ha : a ∈ Ioc (0:ℝ) (3/25)) (hx : x ∈ Ioc (0:ℝ) (3/25))
    (hy : y ∈ Icc (0:ℝ) (3/5)) (hn : 0 < N)
    (hδ : 0 < δ) (hc : 1 ≤ C) (hk : C ≤ K) (hb : ComponentCap δ C K)
    (hp : ∀ i, Parameters δ C (warpedP N y a x i) (pathShapeDot N y a x i)
        (pathMean N a l u x i) (pathMeanDot N a l u x i) (cross N a x i) (crossDot N a x i))
    (X : Point2) :
    |scoreDerivativePointwise (weight N) (pathDensity N y a l u) (cross N a) (crossDot N a)
        (pathScore N y a l u) (pathTime N y a l u) (pathGrad N y a l u) x X| ≤
      majorant δ C K X := by
  have h₀ := warp_proper ha hx hy hn
  have h₁ := hc.trans hk
  have h₂ : 0 ≤ K := zero_le_one.trans h₁
  have hi (i : Fin (count N)) := hb.spread h₂ hk (hp i) X
  have hj := averaged_tail (R:=pathDensity N y a l u x) (X:=X) h₀.nonneg h₀.mass
    (fun i => (hp i).pos.normal_gaussianEnvelope_bound _ hδ hc (hp i).det (hp i).base X)
  have h := (regular_family ha hx hy hn l u).point_cap
    (x:=x) (A:=pathDensity N y a l u) (B:=pathTime N y a l u) (C:=pathScore N y a l u)
    (V:=cross N a) (W:=crossDot N a)
    (h₁.trans (poly_ge h₂ X)) hj (fun i => (hi i).1) (fun i => (hi i).2.1)
    (fun i => (hi i).2.2.1) (fun i => (hi i).2.2.2.1) (fun i => (hi i).2.2.2.2)
  apply h.trans_eq
  unfold poly majorant
  ring

theorem domination_of_caps (hh : ∀ δ C : ℝ, 0 < δ → 1 ≤ C → ∃ K, C ≤ K ∧ ComponentCap δ C K) :
    LocalDomination := by
  intro y hy N hn x hx l u
  have hx' := Ioo_subset_Ioc_self hx
  have hy' := Ioc_subset_Icc_self hy
  obtain ⟨δ,C,hδ,hc,he⟩ := path_parameters hx' hx' hy' hn l u
  obtain ⟨K,hk,hb⟩ := hh δ C hδ hc
  have hc' := zero_lt_one.trans_le hc
  refine ⟨_,majorant_int hδ hc' (hc'.le.trans hk),?_⟩
  filter_upwards [he,isOpen_Ioo.mem_nhds hx] with r hp hr
  exact path_bound hx' (Ioo_subset_Ioc_self hr) hy' hn hδ hc hk hb hp

#print axioms path_bound
#print axioms domination_of_caps

end Bayes

end Arc

end
end Landau.Sharp
