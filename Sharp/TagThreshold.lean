module
public import Sharp.TagIdentify
public import Sharp.TagOptimal
public import Sharp.TagRegular
public import Sharp.TagSupport
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


open Landau.Velocity.Atom
variable [NeZero d] {ι : Type*} [Fintype ι] {A : Cloud ι d} {δ : ℝ}

def tagLogKernel (A : Cloud ι d) (δ t : ℝ) (k : ι) :=
  logMix (tagResidualCurve A.start δ (A.z k) t) 1 (bandClock d δ t)

theorem tag_prepared (hd : 2 ≤ d) (hs : Standard A.start)
    (hδ : MinDiffusion A.start δ) (ht : 0 < t) (k : ι) :
    Prepared (tagLogKernel A δ t k) ∧
    ∀ i, info (tagLogKernel A δ t k) i ≤ (bandClock d δ t)⁻¹ := by
  have h : LinearLaw (tagResidual A.start δ) (tagResidualCurve A.start δ (A.z k)) :=
    tagResidualSystem_linear_solution hs hd hδ.1 hδ.2.2 _
  have := h.prob t ht.le
  have hb := bandClock_pos_of_pos hd hδ.1 hδ.2.1 ht
  exact ⟨(h.second t ht.le).prepared_mix_general 1 hb,
    fun i => (h.second t ht.le).info_le_inv _ hb i⟩

theorem tag_logs_of_deriv (hd : 2 ≤ d) (hs : Standard A.start)
    (hδ : MinDiffusion A.start δ)
    (he : ∀ k, branchDerivative (prescribed A.start) (tagHeatBranch A.start δ (A.z k)))
    (ht : 0 < t) : TagLogs A t (tagLogKernel A δ t) :=
  fun k => ⟨tagFields_of_prepared (tag_prepared hd hs hδ ht k).1,
    tag_branch_identify hd hs hδ he ht k⟩

omit [NeZero d] in
theorem tag_info_bound {u : ι → Space d → ℝ} {i : Fin d} {B : ℝ}
    (hi : ∀ k, info (u k) i ≤ B) : tagInfo A u i ≤ B := by
  calc
    _ ≤ ∑ k, A.p k * B := Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (hi k) (A.positive k).le
    _ = _ := by rw [← Finset.sum_mul,A.total,one_mul]

theorem tag_cap_of_deriv (hv : MomentFlow ν) (h₀ : ν 0 = A.start)
    (hs : Standard A.start) (hδ : MinDiffusion A.start δ)
    (he : ∀ k, branchDerivative (prescribed A.start) (tagHeatBranch A.start δ (A.z k)))
    (ht : 0 < t) :
    dissipationAt ν t ≤
      clockPrice hv.dim hs t (fun _ => (bandClock d δ t)⁻¹) (clockProjection A.start t) := by
  obtain ⟨E,_,_,_⟩ := universal_realization hv.dim
  exact tag_price E hv h₀ hs ht (tag_logs_of_deriv hv.dim hs hδ he ht)
    (fun i => tag_info_bound fun k => (tag_prepared hv.dim hs hδ ht k).2 i)
    (clockProjection A.start t)

#print axioms tag_prepared
#print axioms tag_cap_of_deriv

end
end Landau.Sharp
