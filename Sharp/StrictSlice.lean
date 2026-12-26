module
public import Sharp.SliceComparison
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000

open Landau.Dynamics Landau.Velocity.Walk


def StrictSliceBounds {d : ℕ} (t : ℝ) (T I : Fin d → ℝ) : Prop :=
  (∀ i, 0 < T i) ∧ ∑ i, T i = (d:ℝ) ∧
    (∀ i, 1/(1-thermalFactor d t+thermalFactor d t*T i) < I i) ∧
    (∀ i, fisherClock d t*I i < 1)

theorem reciprocal_mix {x a : ℝ} (hx : 0 < x) (ha : a ∈ Ioo (0:ℝ) 1) :
    1/((1-a)*x+a) ≤ (1-a)*(1/x)+a := by
  have h₀ := ha.1
  have h₁ := sub_pos.mpr ha.2
  have hd : 0 < (1-a)*x+a := by positivity
  field_simp
  linarith only [mul_nonneg (mul_nonneg h₀.le h₁.le) (sq_nonneg (x-1))]

theorem strict_slice_mix {d : ℕ} {t a : ℝ} {T I : Fin d → ℝ}
    (hd : 2 ≤ d) (ht : 0 < t) (hw : SliceBounds t T I) (ha : a ∈ Ioo (0:ℝ) 1) :
    StrictSliceBounds t (fun i => (1-a)*T i+a)
      (fun i => (1-a)*I i+a*((1+1/fisherClock d t)/2)) := by
  let f := fisherClock d t
  let R := thermalFactor d t
  have hR := thermalFactor_pos d t
  have hr := thermal_strict hd ht
  have hs := scale_range ht
  have hf : 0 < f :=
    (mul_pos (heatRatio_pos hd _) (sq_pos_of_pos hs.1)).trans_le (damped_clock hd ht.le)
  have hf' : f < 1 :=
    (clock_cold hd ht).trans_lt ((mul_le_of_le_one_left (sub_nonneg.mpr hr.le) hs.2.le).trans_lt
      (sub_lt_self _ hR))
  have h₀ := ha.1
  have h₁ := sub_pos.mpr ha.2
  obtain ⟨hT,he,hi,hj⟩ := hw
  refine ⟨fun i => by have := hT i;positivity,?_,?_,?_⟩
  · rw [Finset.sum_add_distrib,← Finset.mul_sum,he,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  · intro i
    have hx : 0 < 1-R+R*T i := add_pos_of_pos_of_nonneg (sub_pos.mpr hr)
      (mul_nonneg hR.le (hT i))
    have he' : 1-R+R*((1-a)*T i+a) = (1-a)*(1-R+R*T i)+a := by ring
    change 1/(1-R+R*((1-a)*T i+a)) < (1-a)*I i+a*((1+1/f)/2)
    rw [he']
    apply lt_of_le_of_lt (reciprocal_mix hx ha)
    have hlt : 1 < 1/f := (lt_div_iff₀ hf).mpr (by linarith)
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hi i) h₁.le)
      (lt_mul_of_one_lt_right h₀ (by linarith))
  intro i
  change f*((1-a)*I i+a*((1+1/f)/2)) < 1
  have ha' : f*((1+1/f)/2) < 1 := by field_simp;linarith
  have hi' : f*I i ≤ 1 := hj i
  linarith only [mul_lt_mul_of_pos_left ha' h₀,mul_le_mul_of_nonneg_left hi' h₁.le]

end
end Landau.Sharp
