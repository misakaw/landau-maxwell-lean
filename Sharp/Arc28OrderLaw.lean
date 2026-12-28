module
public import Sharp.Arc28Order
public import Sharp.AngleLaw28Noncentral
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

variable {i j : Fin 2} {δ : ℝ}

theorem matrix_order (hj : i ≠ j) (δ s : ℝ) :
    ![PlaneTilt.matrix j δ s j,PlaneTilt.matrix j δ s i] = PlaneTilt.matrix 0 δ s := by
  funext k
  fin_cases k <;> simp [PlaneTilt.matrix,hj]

theorem chart_second (hj : i ≠ j) (ρ : Measure Point2) :
    (∫ Y, r2 Y ∂(chart hj).image 1 ρ) = ∫ X, r2 X ∂ρ := by
  rw [(chart hj).image_integral zero_lt_one ρ r2]
  have he : (fun X => r2 ((chart hj).act X)) = r2 := by
    funext X
    rw [Similarity.act,show (chart hj).offset=0 from rfl,add_zero,(chart hj).square]
    exact one_mul _
  rw [he,one_mul]

theorem ordered_law (hj : i ≠ j) {ξ : Curve 2}
    (h : LinearLaw (PlaneTilt.matrix 0 δ) ξ) :
    LinearLaw (PlaneTilt.matrix j δ) (similarityImageCurve (chart hj) ξ) where
  dim := h.dim
  prob t ht := by
    have hp := h.prob t ht
    change IsProbabilityMeasure ((chart hj).image 1 (ξ t))
    constructor
    rw [Similarity.image_univ]
    simp [hp.measure_univ]
  second t ht := by
    let _ := h.prob t ht
    exact (chart hj).image_second 1 (h.second t ht)
  bounded b hb := by
    obtain ⟨C,hC⟩ := h.bounded b hb
    refine ⟨C,fun t ht => ?_⟩
    rw [similarityImageCurve,chart_second]
    exact hC _ ht
  cont φ hc hk := by
    apply (h.cont (φ ∘ (chart hj).act) (hc.comp (chart hj).continuous) ((chart hj).compact hk)).congr
    intro t _
    change pairing ((chart hj).image 1 (ξ t)) φ = pairing (ξ t) (φ ∘ (chart hj).act)
    rw [Similarity.image_pairing _ zero_lt_one,one_mul]
  equation φ hφ hk := by
    have heq := h.equation (φ ∘ (chart hj).act) (hφ.comp (chart hj).smooth) ((chart hj).compact hk)
    refine heq.congr_on ?_ ?_
    · intro t _
      rw [similarityImageCurve,Similarity.image_pairing _ zero_lt_one,one_mul]
    intro t _
    rw [similarityImageCurve,Similarity.image_pairing _ zero_lt_one,one_mul,
      ← chart_equation hj _ hφ,matrix_order hj]

theorem physical_linear (j : Fin 2) (hd : δ ∈ Ioo (0:ℝ) 1) (Y : Point2) :
    LinearLaw (PlaneTilt.matrix j δ) (PlaneTilt.kernel j δ Y) := by
  obtain ⟨hs,he,_⟩ := PlaneTilt.example_correct j hd
  have h := AngleLaw28.tagLaw_linear _ Y hs
  rw [PlaneTilt.matrix_identity hs he,PlaneTilt.kernel_identity hs he] at h
  exact h

theorem kernel_order (hj : i ≠ j) (hd : δ ∈ Ioo (0:ℝ) 1) (hr : 0 ≤ r) (l u : ℝ) :
    PlaneTilt.kernel j δ (l • e j+u • e i) r =
      (chart hj).image 1 (PlaneTilt.kernel 0 δ ![l,u] r) := by
  have ha := physical_linear j hd (l • e j+u • e i)
  have hb := ordered_law hj (physical_linear 0 hd ![l,u])
  obtain ⟨hs,he,_⟩ := PlaneTilt.example_correct j hd
  have hc (t : ℝ) (ht : 0 ≤ t) : Allowed (PlaneTilt.matrix j δ t) := by
    rw [← PlaneTilt.matrix_identity hs he]
    exact hs.prescribed_allowed le_rfl ht
  refine CommonLinear.unique ha hb (fun k => (PlaneTilt.matrix_cont _ _ _).continuousOn) hc ?_ hr
  unfold similarityImageCurve PlaneTilt.kernel
  rw [System.curve_zero,System.curve_zero,Similarity.image,Measure.map_dirac,chart_act]
  simp

#print axioms ordered_law
#print axioms kernel_order

end Arc

end
end Landau.Sharp
