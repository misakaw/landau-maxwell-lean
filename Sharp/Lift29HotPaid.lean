module
public import Sharp.Lift29HotOne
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

variable [NeZero d] {ι : Type*} [Fintype ι] {B : Cloud ι d} {A : Scheme d}
    {G : Profile} {C L : ℝ → ℝ} {W V : ι → ℝ → Form d}


theorem aggregate (hW : Laws W B k T) (hd : 2 ≤ d) (hv : MomentFlow ν)
    (he : ν 0 = B.start) (ht : 0 < T) (a b : ℝ) :
    0 ≤ tagInfo B (tagLogKernel B 0 T) k + 2*b + b^2*clockVar B.start T k +
      2*a*b*(T*Real.exp (-2*T)*diffusivity B.start k) - a*payment B k T +
        a^2*(T*diffusivity B.start k/2) := by
  have hs : Standard B.start := he ▸ hv.normal 0 le_rfl
  have hm : MinDiffusion B.start 0 := he ▸ min_zero hv
  have hu := tag_logs_of_deriv hd hs hm (fun i => tag_branch_derivative hd hs hm (B.z i)) ht
  let w := tagLogKernel B 0 T
  have hx (i : ι) : 0 ≤ B.p i*info (w i) k + 2*b*B.p i +
      b^2*(B.p i*Velocity.diagonal (tagFlow B i T) k) -
      b^2*(B.p i*(center B T i k)^2) +
      2*a*b*(T*Real.exp (-2*T))*(B.p i*transverse k (B.z i)) -
      a*2*(B.p i*W i T (D k (w i))) + (a^2*T/2)*(B.p i*transverse k (B.z i)) := by
    have hh := mul_nonneg (B.positive i).le (per_label hW hd hs ht hu i a b)
    rw [hW.hot hd hs ht.le] at hh
    unfold w
    linarith only [hh]
  have hh := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => hx i)
  have ht' : (∑ i, B.p i*Velocity.diagonal (tagFlow B i T) k) = clockTemp B.start T k :=
    congrFun (tag_pool hv he ht) k
  have hv' : (∑ i, B.p i*(center B T i k)^2) = meanSq B.start T k :=
    congrFun (center_pool B T) k
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib] at hh
  simp only [← Finset.mul_sum,B.total,ht',hv',transverse_sum hd hs] at hh
  rw [payment_eq hW hd hs ht,clockVar,tagInfo,cross]
  unfold meanSq w at hh
  linarith only [hh]

theorem projected (hd : 2 ≤ d) (hv : MomentFlow ν) (he : ν 0 = B.start)
    (ht : 0 < T) (k : Fin d) (a : ℝ) :
    a * payment B k T ≤ tagInfo B (tagLogKernel B 0 T) k +
      a^2*(T*diffusivity B.start k/2) -
      (1+a*(T*Real.exp (-2*T)*diffusivity B.start k))^2/clockVar B.start T k := by
  have hs : Standard B.start := he ▸ hv.normal 0 le_rfl
  obtain ⟨W,hw⟩ := laws hd hs ht k
  have hc := clockVar_pos hd hs ht k
  have hh := aggregate hw hd hv he ht a
    (-(1+a*(T*Real.exp (-2*T)*diffusivity B.start k))/clockVar B.start T k)
  field_simp at hh ⊢
  linarith only [hh]

#print axioms projected

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
