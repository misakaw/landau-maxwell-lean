module
public import Sharp.Residual28Path
public import Sharp.Reserve28Bound
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

namespace Delta

def slopeFloor (μ : Measure (Space d)) (k : Fin d) (t x c h v κ : ℝ) (i : Fin d) :=
  2 * α μ k t x h κ i * slopeNum μ k t x c h v κ i -
  2 * (α μ k t x h κ i)^2 * clockVarHalf μ t i -
  4*c * β k x κ i * meanSq μ t i -
  4*(β k x κ i)^2 * meanSq μ t i

theorem floor_diff (hd : 2 ≤ d) (hs : Standard μ) (k : Fin d) (i : Fin d)
    {X H : ℝ → ℝ} {c v : ℝ} (hx : HasDerivAt X c t) (hh : HasDerivAt H v t)
    (ht : 0 < t) (κ : ℝ) :
    HasDerivAt (fun s => floor μ k s (X s) (H s) κ i)
      (slopeFloor μ k t (X t) c (H t) v κ i) t := by
  have hv := clockVar_pos hd hs ht i
  have hf := clockVar_deriv μ t i
  have hn := num_diff hd hs k i hx hh κ
  have hb : HasDerivAt (fun s => β k (X s) κ i) (-2*c) t :=
    (hx.const_mul (-2)).add_const _
  have ha : HasDerivAt (fun s => α μ k s (X s) (H s) κ i)
      ((slopeNum μ k t (X t) c (H t) v κ i * clockVar μ t i -
        numerator μ k t (X t) (H t) κ i * (2*clockVarHalf μ t i)) / (clockVar μ t i)^2)
      t := hn.div hf hv.ne'
  unfold floor
  simp only [sq]
  apply (((ha.mul ha).mul hf).add
    ((hb.mul hb).mul (Ray.meanSq_hasDerivAt μ i t))).congr_deriv
  simp only [Pi.mul_apply]
  rw [numerator_eq hd hs k ht]
  unfold slopeFloor
  field_simp
  ring

theorem floor_initial (μ : Measure (Space d)) (k : Fin d) (κ : ℝ) (i : Fin d) :
    floor μ k 0 0 0 κ i = κ^2 * (if i=k then 0 else Velocity.diagonal μ i) := by
  rw [floor,var_zero]
  by_cases hi : i=k <;> simp [β,Ray.side,hi,meanSq]

theorem alpha_limit (hd : 2 ≤ d) (hs : Standard μ) (k : Fin d) (i : Fin d)
    {X H : ℝ → ℝ} {c v : ℝ} (hx : HasDerivAt X c 0) (hh : HasDerivAt H v 0)
    (hx₀ : X 0 = 0) (hh₀ : H 0 = 0) (hp : 0 < diffusivity μ i) (κ : ℝ) :
    ∃ a : ℝ, Tendsto (fun s => α μ k s (X s) (H s) κ i) (𝓝[>] (0:ℝ)) (𝓝 a) := by
  have hV := Chord.first_limit (var_zero μ i) (clockVar_deriv μ 0 i)
  have hn := num_diff hd hs k i hx hh κ
  have hz : numerator μ k 0 (X 0) (H 0) κ i = 0 := by
    simp [numerator,hx₀,hh₀,Ray.Jpool_initial,Ray.responseChi,Ray.side,meanSq]
  have hf := Chord.first_limit hz hn
  have hv : 0 < 2*clockVarHalf μ 0 i := by
    rw [half_eq hd hs,var_zero,sub_zero,show prescribed μ 0 i = diffusivity μ i by
      simp [prescribed,thermalFactor] ]
    positivity
  refine ⟨_,(hf.div hV hv.ne').congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s ha
  have hpos : 0 < s := ha
  exact div_div_div_cancel_right₀ hpos.ne' _ _

#print axioms floor_diff
#print axioms alpha_limit

end Delta

end Dual

end
end Landau.Sharp
