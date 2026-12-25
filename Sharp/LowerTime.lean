module
public import Sharp.InteriorData
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} {ν : Curve d} {t a b : ℝ}

variable {δ A B : ℝ}


theorem min_interior (hv : MomentFlow ν) (h : InteriorData (ν 0)) :
    ∃ δ : ℝ, 0 < δ ∧ MinDiffusion (ν 0) δ := by
  have hd := hv.dim
  have : NeZero d := ⟨by omega⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (diffusivity (ν 0))
    Finset.univ_nonempty
  exact ⟨_,(h i).2,min_of_lower hv (h i).2.le (fun j => hi j (Finset.mem_univ _))⟩

theorem min_regular (hv : MomentFlow ν) (h : MinDiffusion (ν 0) δ) (n : ℕ) :
    MinDiffusion (regularPath ν n 0) δ := by
  have hd := hv.dim
  have hq := order_pos hd
  have hs := (rescaling_reg n).2.1
  have he := (rescaling_reg n).2.2
  refine ⟨h.1,h.2.1,fun i => ?_⟩
  have hh : diffusivity (regularPath ν n 0) i =
      (regR n)^2 * diffusivity (ν 0) i + regS n := by
    rw [diffusivity,regularPath_temp hv,sourceTemperature,diffusivity]
    field_simp
    unfold order
    linear_combination -(d:ℝ) * he
  rw [hh]
  have ha := mul_le_mul_of_nonneg_left (h.2.2 i) (sq_nonneg (regR n))
  have hb := mul_le_mul_of_nonneg_right h.2.1 hs.le
  linarith only [ha,hb,congrArg (fun z : ℝ => z*δ) he]

def lowerTime (d : ℕ) (δ : ℝ) := δ / (3*((d:ℝ)/order d)^2)

theorem lowerTime_pos (hd : 2 ≤ d) (h : 0 < δ) : 0 < lowerTime d δ := by
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hq := order_pos hd
  unfold lowerTime
  positivity

theorem core_lowerTime {μ : Measure (Space d)} (hd : 2 ≤ d) (h : MinDiffusion μ δ)
    (ha : CoreWindow μ t) : lowerTime d δ < t := by
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hq := order_pos hd
  obtain ⟨_,_,i,_,hi,_⟩ := ha
  have hh := (h.2.2 i).trans_lt hi
  have he : scale t ≤ 2*t := by unfold scale;linarith only [Real.add_one_le_exp (-2*t)]
  rw [lowerTime,div_lt_iff₀ (by positivity)]
  unfold firstWidth at hh
  linarith only [hh,mul_le_mul_of_nonneg_left he (sq_nonneg ((d:ℝ)/order d))]

#print axioms min_regular
#print axioms core_lowerTime

end
end Landau.Sharp
