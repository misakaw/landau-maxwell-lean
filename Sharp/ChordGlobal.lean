module
public import Sharp.ChordPhysical
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


def clockHalf (μ : Measure (Space d)) (t : ℝ) (i : Fin d) :=
  relaxationRate d * (1-clockTemp μ t i) / 2

def directionalPrice (hd : 2 ≤ d) (hs : Standard μ) (t : ℝ) (I : Space d) :=
  ∑ i, (clockHalf μ t i / clockTemp μ t i +
    Real.sqrt (I i-1/clockTemp μ t i) *
    Real.sqrt (clockCoordSpeed hd hs i t - clockHalf μ t i ^ 2 / clockTemp μ t i))

theorem clockTemp_pos (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t) (i : Fin d) :
    0 < clockTemp μ t i := by
  have hc := clockVar_pos hd hs ht i
  unfold clockVar at hc
  exact lt_of_le_of_lt (mul_nonneg (sq_nonneg _) (hs.diag_nonneg i)) (sub_pos.mp hc)

theorem directional_price (hv : MomentFlow ν) (he : ν 0 = μ)
    (hs : Standard μ) (ht : 0 < t) {I : Space d}
    (hI : ∀ i, TestCap (ν t) i (I i)) :
    dissipationAt ν t ≤ directionalPrice hv.dim hs t I := by
  have hd := hv.dim
  have : NeZero d := ⟨by omega⟩
  have := hs.prob
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  obtain ⟨V,h⟩ := clock_derivative_exists E hv he ht
  have hy := h.tangent hv he ht
  obtain ⟨U,hu,hc,hi⟩ := tangent_realization hv ht hy
  rw [hi,tangentPair,directionalPrice]
  refine Finset.sum_le_sum fun i _ => ?_
  have h₀ := hv.normal t ht.le
  have ht' := (h₀.mean_second i).preserving hy.1
  have hr := tangent_covariance hv ht hy i
  rw [varianceRate,← clockTemp_eq hv he ht.le] at hr
  have hh : (∫ p, (clockPosition E μ t p i)^2 ∂E.P.prod μ) = clockTemp μ t i :=
    ht'.value.trans (clockTemp_eq hv he ht.le i).symm
  exact projected_optimum (clockTemp_pos hd hs ht i) (hu (.inl i)).1
    (clock_mem E hv he ht i) (h.1 i) (score_coordinate h₀ hy.1 hu i) hh hr
    (clock_speed_coordinate E hv he hs ht h.1 h.2 i) ((hI i).optimal hv ht hy.1 hu hc)

/-- Unconditional positive-time bound. All entries of the price depend
only on the initial diagonal second moments, dimension and time. -/
theorem chord_global (hv : MomentFlow ν) (he : ν 0 = μ)
    (hs : Standard μ) (ht : 0 < t) {δ β : ℝ}
    (hδ : MinDiffusion μ δ) (hβ : δ < β) (htop : β ≤ 2)
    (hm : ∀ i, diffusivity μ i ≤ β) :
    dissipationAt ν t ≤ directionalPrice hv.dim hs t (chordInfo μ δ β t) := by
  have hd := hv.dim
  have : NeZero d := ⟨by omega⟩
  exact directional_price hv he hs ht (chord_measure_test hv he hδ hβ htop hm ht)

theorem chord_global_zero (hv : MomentFlow ν) (ht : 0 < t) :
    dissipationAt ν t ≤ directionalPrice hv.dim (hv.normal 0 le_rfl) t
      (chordInfo (ν 0) 0 ((d:ℝ)/order d) t) := by
  have hs := hv.normal 0 le_rfl
  have hδ : MinDiffusion (ν 0) 0 := ⟨le_rfl,zero_le_one,hs.diffusivity_nonneg hv.dim⟩
  obtain ⟨hβ,htop,hm⟩ := chord_top hv.dim hs hδ
  exact chord_global hv rfl hs ht hδ hβ htop hm

#print axioms chord_global
#print axioms chord_global_zero

end
end Landau.Sharp
