module
public import Sharp.StripGains
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000


variable {d : ℕ} {ν : Curve d} {t a b : ℝ}

variable {δ A B : ℝ}


def archBase (m : ℝ) := 1-(1-2*m)*(5/4)*(33/40)^2-2*m*(2/3)^2
def archSlope (m : ℝ) := -2*((1-2*m)*(5/4)*(33/40)+2*m*(2/3))
def archBend (m : ℝ) := -((1-2*m)*(5/4)+2*m)

theorem arch_range {s m : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1)
    (hm : 0 ≤ m) (hm' : m ≤ 1/2) :
    archBase m-archSlope m*s+archBend m*s^2 ∈ Icc (0:ℝ) 1 := by
  have he : archBase m-archSlope m*s+archBend m*s^2 =
      1-(1-2*m)*(5/4)*(s-33/40)^2-2*m*(s-2/3)^2 := by
    unfold archBase archSlope archBend
    ring
  have hp : 0 ≤ 1-2*m := by linarith
  rw [he]
  have h₁ : 5/4*(s-33/40)^2 ≤ 1 := by nlinarith [mul_nonneg hs (sub_nonneg.mpr ht)]
  have h₂ : (s-2/3)^2 ≤ 1 := by nlinarith [mul_nonneg hs (sub_nonneg.mpr ht)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₁ hp,mul_le_mul_of_nonneg_left h₂ hm]
  exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))

theorem arch_certificate {s m : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1)
    (hm : 0 ≤ m) (hm' : m ≤ 1/2) :
    (1+m)*(1-2*m*s)*((3+m/2)*s/(3/5+2/5*s)-5/2*s^2) ≤
      archBase m-2*archSlope m*s+3*archBend m*s^2 +
        m/(1+m)*(archBase m-archSlope m*s+archBend m*s^2)^2 := by
  have h₀ := gain0_pos hs ht
  have h₁ := gain1_pos hs ht
  have h₂ := gain2_pos hs ht
  have h₃ := gain3_pos hs ht
  have h₄ := gain4_pos hs ht
  have hp : 0 ≤ 1-2*m := by linarith
  have hsum : 0 ≤ gain0 s*(1-2*m)^4+gain1 s*(2*m)*(1-2*m)^3+
      gain2 s*(2*m)^2*(1-2*m)^2+gain3 s*(2*m)^3*(1-2*m)+gain4 s*(2*m)^4 := by positivity
  have hu : 0 < (3:ℝ)/5+2/5*s := by positivity
  rw [mul_sub,← mul_div_assoc,sub_le_iff_le_add,div_le_iff₀ hu]
  apply le_of_mul_le_mul_left _ (show 0 < 1+m by positivity)
  have hr (A B X H : ℝ) : (1+m)*((A+m/(1+m)*X+B)*H) =
      ((1+m)*A+m*X+(1+m)*B)*H := by field_simp
  rw [hr]
  unfold archBase archSlope archBend
  unfold gain0 gain1 gain2 gain3 gain4 at hsum
  linarith only [hsum]

#print axioms arch_range
#print axioms arch_certificate

end
end Landau.Sharp
