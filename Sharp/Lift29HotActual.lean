module
public import Sharp.Lift29HotCov
public import Sharp.Lift29HotModel
public import Sharp.Lift29HotRaw
public import Sharp.Beam28Rich
public import Sharp.Turn29CenterMass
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


def Laws (W : ι → ℝ → Form d) (B : Cloud ι d) (k : Fin d) (T : ℝ) :=
  ∀ i, Model (W i) (prescribed B.start) (tagFlow B i) k (arm k (B.z i)) T

def cross (B : Cloud ι d) (k : Fin d) (T : ℝ) (W : ι → ℝ → Form d) :=
  2*∑ i, B.p i* W i T (D k (tagLogKernel B 0 T i))

/-- The original physical law for each starting point determines
a signed perturbation, even for a degenerate initial covariance. -/
theorem laws (hd : 2 ≤ d) (hs : Standard B.start) (hT : 0 < T) (k : Fin d) :
    ∃ W, Laws W B k T := by
  have hr := rich hd hs
  have hx (i : ι) : ∃ V, Model V (prescribed B.start) (tagFlow B i) k (arm k (B.z i)) T := by
    have ht := CommonLinear.prescribed_law hd hs (dirac_second (B.z i)) zero_lt_one
    exact model hd (hr.law _) ht.prob hT (fun _ hx => (hs.prescribed_allowed hd hx.1.le).1)
      (fun j => (prescribed_cont _ j).continuousOn) k (arm k (B.z i))
  choose W hW using hx
  exact ⟨W,hW⟩

theorem Laws.hot (h : Laws W B k T) (hd : 2 ≤ d) (hs : Standard B.start) (ht : 0 ≤ T)
    (i : ι) :
    W i T (fun v => v k) = T*Real.exp (-2*T)*transverse k (B.z i) :=
  (h i).eqn.first hd ((rich hd hs).law _) ⟨ht,le_rfl⟩
    (fun _ ht j => center_mean hd hs ht.1 i j)

omit [NeZero d] in
theorem transverse_sum (hd : 2 ≤ d) (hs : Standard B.start) (k : Fin d) :
    (∑ i, B.p i*transverse k (B.z i)) = diffusivity B.start k := by
  have hx (v : Space d) : transverse k v = others (vSq v) k / order d := by
    rw [transverse,Shift.off_sq]
    rfl
  have hq := order_pos hd
  simp only [hx,← mul_div_assoc,← Finset.sum_div]
  have hh := Center.cloud_sum hd B hs k
  simp only [Center.transverse_eq] at hh
  rw [hh,mul_div_cancel_left₀ _ hq.ne']

#print axioms laws
#print axioms transverse_sum

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
