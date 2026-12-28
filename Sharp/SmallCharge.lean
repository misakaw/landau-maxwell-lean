module
public import Sharp.TagOptimal
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Small

def charge (C H V I : ℝ) := H/C + Real.sqrt (I-1/C)*Real.sqrt (V-H^2/C)

theorem mono {C H V W I J : ℝ} (hV : V ≤ W) (hI : I ≤ J) :
    charge C H V I ≤ charge C H W J := by
  exact add_le_add le_rfl (mul_le_mul (Real.sqrt_le_sqrt (sub_le_sub hI le_rfl))
    (Real.sqrt_le_sqrt (sub_le_sub hV le_rfl)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem rescale (C H V I : ℝ) (ht : 0 < t) (ha : 0 < a) :
    t * charge C H V I = charge (C/a) (t/a*H) (t^2/a*V) (a*I) := by
  have h₁ : t/a*H/(C/a) = t*(H/C) := by
    rw [div_div_eq_mul_div]
    field_simp
  have h₂ : a*I - 1/(C/a) = a*(I - 1/C) := by
    rw [div_div_eq_mul_div]
    ring
  have h₃ : t^2/a*V - (t/a*H)^2/(C/a) = t^2/a*(V-H^2/C) := by
    rw [div_div_eq_mul_div,mul_sub]
    congr 1
    rw [← mul_div_assoc]
    congr 1
    field_simp
  unfold charge
  rw [h₁,h₂,h₃,mul_add,Real.sqrt_mul ha.le,Real.sqrt_mul (by positivity : 0 ≤ t^2/a)]
  have he : Real.sqrt a*Real.sqrt (t^2/a) = t := by
    rw [← Real.sqrt_mul ha.le,mul_div_cancel₀ _ ha.ne',Real.sqrt_sq ht.le]
  rw [mul_mul_mul_comm,he]

theorem hot_scale (C H V I : ℝ) (ht : 0 < t) :
    t * charge C H V I = charge (C/t^2) (H/t) V (t^2*I) := by
  rw [rescale C H V I ht (sq_pos_of_pos ht),div_self (by positivity),one_mul,
    show t/t^2*H = H/t by field_simp]

theorem cold_scale (C H V I : ℝ) (ht : 0 < t) :
    t * charge C H V I = charge (C/t) H (t*V) (t*I) := by
  rw [rescale C H V I ht ht,div_self ht.ne',one_mul,show t^2/t=t by field_simp]

theorem charge_cont (C H V I : ℝ) (hc : C ≠ 0) {ι : Type*} {l : Filter ι}
    {f g u v : ι → ℝ} (hf : Tendsto f l (𝓝 C)) (hg : Tendsto g l (𝓝 H))
    (hu : Tendsto u l (𝓝 V)) (hv : Tendsto v l (𝓝 I)) :
    Tendsto (fun x => charge (f x) (g x) (u x) (v x)) l (𝓝 (charge C H V I)) :=
  (hg.div hf hc).add ((hv.sub (tendsto_const_nhds.div hf hc)).sqrt.mul
    (hu.sub ((hg.pow 2).div hf hc)).sqrt)

#print axioms hot_scale
#print axioms cold_scale
#print axioms charge_cont

end Small

end
end Landau.Sharp
