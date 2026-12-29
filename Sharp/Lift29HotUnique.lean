module
public import Sharp.Lift29HotActual
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat
namespace Hot
open Turn
variable {d n m : ℕ} {x z M p : Space d} {f g : Scalar d} {i j k : Fin d}
  {ν : Curve d} {μ : Measure (Space d)} {t s a b T r P l c v u : ℝ}

theorem Represented.unique [IsProbabilityMeasure μ] {U V : Form d} (h : Tails μ) (hd : Detect μ)
    (hu : Represented U μ) (hv : Represented V μ)
    (he : ∀ {n : ℕ} {g : Scalar d}, Poly n g → U g = V g)
    (hf : ContDiff ℝ ∞ f) (hm : ∀ c, MemLp (X c f) 2 μ) (k : Fin d) :
    U (D k f) = V (D k f) := by
  obtain ⟨E,hE⟩ := hu
  obtain ⟨F,hF⟩ := hv
  have hc (L : Lp ℝ 2 μ →L[ℝ] ℝ) : Continuous (fun p : Bundle μ => L (p (.inl k))) :=
    L.continuous.comp (PiLp.continuous_apply _ _ _)
  have hs : (span μ : Set (Bundle μ)) ⊆
      {p | E (p (.inl k)) = F (p (.inl k))} := by
    rintro p ⟨n,g,hg,hp⟩
    have ht := h.lp (hg.dx k)
    have hp' : p (.inl k) = ht.toLp _ :=
      Lp.ext ((hp (.inl k)).trans ht.coeFn_toLp.symm)
    exact (congrArg E hp').trans ((hE _ ht).symm.trans ((he (hg.dx k)).trans
      ((hF _ ht).trans (congrArg F hp'.symm))))
  rw [hE (D k f) (hm (.inl k)),hF (D k f) (hm (.inl k))]
  exact closure_minimal hs (isClosed_eq (hc E) (hc F)) (h.closure hd hf hm)

variable [NeZero d] {ι : Type*} [Fintype ι] {B : Cloud ι d} {A : Scheme d}
    {G : Profile} {C L : ℝ → ℝ} {W V : ι → ℝ → Form d}


/-- The terminal observable is independent of every algebraic choice
of extension off the polynomial tests. -/
theorem cross_unique (h : Laws W B k T) (h' : Laws V B k T)
    (hd : 2 ≤ d) (hs : Standard B.start) (ht : 0 < T) :
    cross B k T W = cross B k T V := by
  have hm : MinDiffusion B.start 0 := ⟨le_rfl,zero_le_one,hs.diffusivity_nonneg hd⟩
  have hu := tag_logs_of_deriv hd hs hm (fun j =>
    tag_branch_derivative hd hs hm (B.z j)) ht
  have hr := rich hd hs
  unfold cross
  congr 1
  refine Finset.sum_congr rfl fun i _ => congrArg (fun x => B.p i*x) ?_
  have : IsProbabilityMeasure (tagLaw B.start (B.z i) 1 T) :=
    (CommonLinear.prescribed_law hd hs (dirac_second (B.z i)) zero_lt_one).prob T ht.le
  refine Represented.unique (hr.tail _ T ht) (hr.detect _ T ht)
    (h i).terminal (h' i).terminal ?_ (hu i).1.smooth ?_ k
  · intro n g hg
    exact (h i).eqn.unique (h' i).eqn (fun j => (prescribed_cont _ j).continuousOn)
      ⟨ht.le,le_rfl⟩ hg
  intro c
  change MemLp _ _ (tagFlow B i T)
  rw [(hu i).2]
  exact (hu i).1.field c

#print axioms cross_unique

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
