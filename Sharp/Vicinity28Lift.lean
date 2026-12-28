module
public import Sharp.Vicinity28Cert
public import Sharp.Beam28Weak
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

open Landau.Velocity.Walk

namespace Vicinity
open Turn

variable {k : Fin d}

theorem Success.apply [NeZero d] {ι : Type*} [Fintype ι] {A : Cloud ι d}
    (h : Success A.start k t) (hv : MomentFlow ν) (he : ν 0 = A.start)
    (hk : ∀ i, Velocity.diagonal A.start i ≤ Velocity.diagonal A.start k) (ht : 0 < t) :
    ScaledD ν t ≤ (d:ℝ)+1 := by
  obtain ⟨p,P,C,hp,hl,h₀,hC,hD,hP,hb⟩ := h
  have hs : Standard A.start := he ▸ hv.normal 0 le_rfl
  have hδ : MinDiffusion A.start 0 := he ▸ min_zero hv
  have hh := physical hv he ht (rich hv.dim hs) hk hδ hp hl h₀ hC hD hP
  apply scale_upper ht
  unfold invoice ceiling at hb
  linarith only [hh,hb]


/-- Transfer from a certificate depending only on the diagonal data.
A finite violating law can be chosen with precisely these same moments. -/
theorem transfer {δ : ℝ} (hv : MomentFlow ν)
    (hm : MinDiffusion (ν 0) (diffusivity (ν 0) k))
    (hδ : diffusivity (ν 0) k ≤ δ) (ht : 0 < t)
    (h : ∀ ρ : Measure (Space d), Standard ρ → diffusivity ρ k ≤ δ → Success ρ k t) :
    ScaledD ν t ≤ (d:ℝ)+1 := by
  have hd := hv.dim
  let : NeZero d := ⟨by omega⟩
  by_contra hbad
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  obtain ⟨ρ,hρ,hfew,hdiag,hviol⟩ := atomic_violation (E:=E) hd hv ht
    (show 0 ≤ (d:ℝ)+1 by positivity) (lt_of_not_ge hbad)
  have : IsProbabilityMeasure ρ := hρ.prob
  obtain ⟨_,_,A,hA⟩ := FewAtoms.cloud hfew hρ.prob
  have hk (i : Fin d) : Velocity.diagonal A.start i ≤ Velocity.diagonal A.start k := by
    rw [hA,hdiag,hdiag]
    have hh := hm.2.2 i
    unfold diffusivity at hh
    have hu := (div_le_div_iff_of_pos_right (order_pos hd)).mp hh
    linarith only [hu]
  have hs : Success A.start k t := by
    rw [hA]
    apply h ρ hρ
    rw [diffusivity,hdiag]
    exact hδ
  obtain ⟨hflow,he⟩ := E.velocity_solution hρ hd
  exact hviol.not_ge (hs.apply hflow (he.trans hA.symm) hk ht)

#print axioms transfer

end Vicinity

end Dual

end
end Landau.Sharp
