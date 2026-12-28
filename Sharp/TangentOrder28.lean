module
public import Sharp.TangentShape28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Tangent

open ProbabilityTheory Landau.Velocity.Atom
open scoped NNReal

variable {q : ℕ} {j : Fin (q+1)} {v x : Space (q+1)} {c θ : ℝ}


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin q → ℝ≥0 → Ω → ℝ}

/-- Identification of the normalized terminal law. The same Brownian
family must work for every offset and positive axial diffusivity. -/
def Identified (P : Measure Ω) (B : Fin q → ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ (j : Fin (q+1)) (c : ℝ), 0 < c → ∀ v : Space (q+1),
    (Moving.tangent j c v).map (normalize j v 1) = pathLaw P B (floorVar q c) (offset j v)

def EntropyFormula (P : Measure Ω) (B : Fin q → ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ (j : Fin (q+1)) (c : ℝ), 0 < c → ∀ v : Space (q+1),
    Moving.H (Moving.tangent j c v) + brownianPsi P B (floorVar q c) (offset j v) =
      -Real.log ((Real.sqrt (width q (v j)))^q * height q)

theorem gain (hq : 0 < q) (hB : ∀ i, IsBrownianReal (B i) P)
    (hi : iIndepFun (fun i w t => B i t w) P)
    (hc : 0 < c) (hθ : θ ∈ Ioo (0:ℝ) 1)
    (j : Fin (q+1)) (v : Space (q+1)) :
    Real.log ((floorVar q (c/θ):ℝ)+q+r2 (offset j v)) -
      Real.log ((floorVar q c:ℝ)+q+r2 (offset j v)) ≤
      2*(brownianPsi P B (floorVar q (c/θ)) (offset j (Moving.zoom j θ v)) -
        brownianPsi P B (floorVar q c) (offset j v)) := by
  have hh := floorVar_mono hq hc.le hθ
  have he := brownianPsi_joint_gain hB hi (floorVar_pos hq hc.le).ne'
    (floorVar q (c/θ) - floorVar q c) (zoom_radius j hθ v)
  rw [add_tsub_cancel_of_le hh,NNReal.coe_sub hh] at he
  rwa [show (floorVar q c:ℝ)+q+r2 (offset j v) +
      ((floorVar q (c/θ):ℝ) - floorVar q c) = (floorVar q (c/θ):ℝ)+q+r2 (offset j v)
      by ring] at he

theorem floorVar_lt (hq : 0 < q) (hc : 0 < c) (hθ : θ ∈ Ioo (0:ℝ) 1) :
    floorVar q c < floorVar q (c/θ) := by
  have hb := base_pos hq
  have ht := hθ.1
  have hh : c < c/θ := (lt_div_iff₀ ht).mpr (mul_lt_of_lt_one_right hc hθ.2)
  change (floorVar q c : ℝ) < (floorVar q (c/θ) : ℝ)
  rw [floorVar_val hq hc.le,floorVar_val hq (by positivity)]
  gcongr

theorem increment_lt (hq : 0 < q) (hB : ∀ i, IsBrownianReal (B i) P)
    (hi : iIndepFun (fun i w t => B i t w) P) (hf : EntropyFormula P B)
    (hc : 0 < c) (hθ : θ ∈ Ioo (0:ℝ) 1)
    (j : Fin (q+1)) (v : Space (q+1)) :
    Moving.increment j c θ v < 0 := by
  have hp := floorVar_pos hq hc.le
  have ht := hθ.1
  have hz : 0 ≤ r2 (offset j v) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hlog : Real.log ((floorVar q c:ℝ)+q+r2 (offset j v)) <
      Real.log ((floorVar q (c/θ):ℝ)+q+r2 (offset j v)) :=
    Real.log_lt_log (by positivity)
      (add_lt_add_left (add_lt_add_left (show (floorVar q c:ℝ) < (floorVar q (c/θ):ℝ) from floorVar_lt hq hc hθ) _) _)
  have h := hf j (c/θ) (by positivity) (Moving.zoom j θ v)
  rw [zoom_axial] at h
  unfold Moving.increment
  linarith only [gain hq hB hi hc hθ j v,hlog,h,hf j c hc v]

theorem order_of_formula (hq : 0 < q) (hB : ∀ i, IsBrownianReal (B i) P)
    (hi : iIndepFun (fun i w t => B i t w) P) (hf : EntropyFormula P B) :
    Moving.TangentOrder (q+1) :=
  fun j _ hc _ _ hθ v => (increment_lt hq hB hi hf hc hθ j v).le

#print axioms order_of_formula

end Tangent

end
end Landau.Sharp
