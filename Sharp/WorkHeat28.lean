module
public import Sharp.WorkScore28
public import Sharp.WorkPair28
public import Sharp.MovingDensity28
public import Sharp.EntropyCoupling
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Work

variable {M : ℝ → Fin d → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

variable {R : Curve d} {β : ℝ → ℝ} {Y Z V : Ω → Space d} {W : ℝ → Ω → Space d}


/-- A positive-time Gaussian convolution. No differentiability of the
smoothing variance or of the underlying curve is assumed here. -/
structure Heat (M : ℝ → Fin d → ℝ) (R ν : Curve d) (β : ℝ → ℝ) : Prop where
  base : LinearLaw M R
  cont : Continuous β
  pos : ∀ t, 0 < t → 0 < β t
  prob : ∀ t, 0 < t → IsProbabilityMeasure (ν t)
  out : ∀ t, 0 < t → ν t = law (logMix (R t) 1 (β t))

def field (R : Curve d) (β : ℝ → ℝ) (t : ℝ) := logMix (R t) 1 (β t)

theorem Heat.prepared (h : Heat M R ν β) (ht : 0 < t) : Prepared (field R β t) := by
  let _ := h.base.prob t ht.le
  exact (h.base.second t ht.le).prepared_mix_general 1 (h.pos t ht)

theorem Heat.mean_log (h : Heat M R ν β) (ht : 0 < t) :
    Mean (ν t) (entropyAt ν t) (field R β t) := by
  have hp := h.prob t ht
  have he : ν t = law (field R β t) := h.out t ht
  rw [he] at hp
  rw [Moving.entropy_eq (h.prepared ht) he,he]
  exact ⟨Moving.integrable_log h.base.dim (h.prepared ht),rfl⟩

theorem Heat.sample_score (h : Heat M R ν β) (ht : 0 < t) (hy : MeasurePreserving Y P (ν t))
    (i : Fin d) :
    MemLp (fun z => D i (field R β t) (Y z)) 2 P ∧
      (∫ z, (D i (field R β t) (Y z))^2 ∂P) ≤ (β t)⁻¹ := by
  let _ := h.base.prob t ht.le
  have hu := h.prepared ht
  rw [h.out _ ht] at hy
  refine ⟨(hu.score i).comp_measurePreserving hy,?_⟩
  have hh := ((mean_pair (hu.score i) (hu.score i)).preserving hy).value
  simp only [sq]
  exact hh.trans_le ((h.base.second t ht.le).info_le_inv _ (h.pos t ht) i)

theorem Heat.preserving (h : Heat M R ν β) (ht : 0 < t)
    (hy : MeasurePreserving Y P (ν t)) (i : Fin d) :
    MemLp (fun z => Y z i) 2 P := by
  rw [h.out _ ht] at hy
  exact ((h.prepared ht).velocity i).comp_measurePreserving hy

#print axioms Heat.sample_score

end Work

end
end Landau.Sharp
