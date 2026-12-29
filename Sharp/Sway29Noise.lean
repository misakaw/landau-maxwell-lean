module
public import Sharp.Sway29Values
public import Sharp.Flex29Fluctuation
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Sway
open Flex AngleMix
variable {d : ℕ}
variable {n : ℕ} {w : Fin n → ℝ}

open scoped Matrix
open Matrix
variable {C P : Fin n → (Mat d)} {c L : ℝ}

private theorem inverse_coordinate_nonneg {P : Mat d} (hP : P.PosDef) (j : Fin d) :
    0 ≤ (P⁻¹) j j := by
  have hQ : (P⁻¹).PosDef := hP.inv
  have hform := (Matrix.posDef_iff_dotProduct_mulVec).mp hQ
  have he : (Pi.single j (1:ℝ) : Space d) ≠ 0 := by
    intro hz
    have hj := congrFun hz j
    simp at hj
  have hquad := hform.2 he
  have hentry : (Pi.single j (1:ℝ) : Space d) ⬝ᵥ
      ((P⁻¹) *ᵥ Pi.single j (1:ℝ)) = (P⁻¹) j j := by
    rw [single_dotProduct]
    simp [Matrix.mulVec]
  simpa [hentry] using hquad.le

def aim (j : Fin d) (H : Fin n → ℝ) (i : Fin n) : Space d :=
  fun k => if j = k then H i else 0

theorem coord (j : Fin d) (H : Fin n → ℝ) (i : Fin n) (u : Space d) :
    dotD (aim j H i) u = H i*u j := by
  simp [dotD,aim,ite_mul]

def loss (w : Fin n → ℝ) (C : Fin n → (Mat d)) (Y : Fin n → Space d)
    (j : Fin d) (H : Fin n → ℝ) :=
  TiltMixed.noise w (kernel C Y) (fun i _ => H i) (fun i X => field C Y i X j)

theorem loss_product (w : Fin n → ℝ) (C : Fin n → (Mat d)) (Y : Fin n → Space d)
    (j : Fin d) (H : Fin n → ℝ) (V : Fin n → Space d) (P : Fin n → (Mat d)) (X : Space d) :
    back w C Y (aim j H) V P X =
      numerator w (kernel C Y) (fun i Z => tang C Y V P i Z * loss w C Y j H i Z) X := by
  have hh : velocityScoreD (aim j H) (field C Y) =
      fun i Z => H i*field C Y i Z j := by
    funext i Z
    exact coord j H i _
  simp only [back,secondTermD,thirdTermD,jointPosteriorProduct,hh,numerator,coord,
    observedNegativeScoreD,loss,TiltMixed.noise,TiltMixed.obs]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem Proper.loss_cost (h : Proper w C) (Y : Fin n → Space d)
    (j : Fin d) (H : Fin n → ℝ) (hv : ∀ i, (C i)⁻¹ j j ≤ c)
    (hc : 0 < c) (hl : 0 < L) (h₂ : ∑ i, w i*(H i)^2 ≤ L)
    (h₄ : ∑ i, w i*(H i)^4 ≤ 3*L^2) :
    ∃ b ≤ 2*c*L, Mean volume b
      (numerator w (kernel C Y) (fun i X => (loss w C Y j H i X)^2)) := by
  obtain ⟨hi,hb⟩ := gaussian_axial_noise_bound C Y H w h.spd j L c hc hl
    h.wt h.tot h₂ h₄ (fun i => inverse_coordinate_nonneg (h.spd i) j) hv
  exact ⟨_,hb,hi,rfl⟩

#print axioms loss_product
#print axioms Proper.loss_cost

end Sway
end
end Landau.Sharp
