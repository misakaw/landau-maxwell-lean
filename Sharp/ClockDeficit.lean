module
public import Sharp.ClockMoment
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


/-- The term left by subtracting the constant equilibrium trace d. -/
def clockDefect (μ : Measure (Space d)) (a b x : ℝ) :=
  (d:ℝ)*clockRate a b - clockSource μ a b x

def clockDeficit (μ : Measure (Space d)) (a b : ℝ) :=
  Real.exp (-clockRate a b) *
    ∫ x in (0:ℝ)..1, Real.exp (clockRate a b*x) * clockDefect μ a b x

theorem clockDefect_cont (μ : Measure (Space d)) (a b : ℝ) :
    Continuous (clockDefect μ a b) :=
  continuous_const.sub (clockSource_cont μ a b)

theorem clockDefect_squares (hd : 2 ≤ d) (hs : Standard μ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    clockDefect μ a b r =
      2*(d:ℝ)*(Real.sqrt a-Real.sqrt b)^2 +
        Real.sqrt a*Real.sqrt b*∑ i,
          (Real.sqrt (prescribed μ (a*r) i) - Real.sqrt (prescribed μ (b*r) i))^2 := by
  have hu := hs.prescribed_allowed hd (mul_nonneg ha hr)
  have hv := hs.prescribed_allowed hd (mul_nonneg hb hr)
  have he (i : Fin d) :
      (Real.sqrt (prescribed μ (a*r) i) - Real.sqrt (prescribed μ (b*r) i))^2 =
      prescribed μ (a*r) i + prescribed μ (b*r) i - 2 * clockCross μ a b r i := by
    unfold clockCross
    rw [sub_sq,Real.sq_sqrt (hu.nonneg i),Real.sq_sqrt (hv.nonneg i)]
    ring
  simp_rw [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hu.trace,hv.trace]
  rw [sub_sq,Real.sq_sqrt ha,Real.sq_sqrt hb]
  unfold clockDefect clockRate clockSource
  ring

theorem clockDeficit_self (hd : 2 ≤ d) (hs : Standard μ) (ha : 0 ≤ a) :
    clockDeficit μ a a = 0 := by
  have he : ∀ x ∈ Set.uIcc (0:ℝ) 1, Real.exp (clockRate a a*x)*clockDefect μ a a x =
      (fun _ => (0:ℝ)) x := by
    rw [Set.uIcc_of_le zero_le_one]
    intro x hx
    rw [clockDefect_squares hd hs ha ha hx.1]
    simp
  rw [clockDeficit,intervalIntegral.integral_congr he]
  simp

def clockGram (μ : Measure (Space d)) (z : Space d) (a b : ℝ) :=
  (d:ℝ) + Real.exp (-clockRate a b)*(r2 z-d) - clockDeficit μ a b

theorem clockGram_self (hd : 2 ≤ d) (hs : Standard μ) (ha : 0 ≤ a) (z : Space d) :
    clockGram μ z a a = (d:ℝ) + Real.exp (-clockRate a a)*(r2 z-d) := by
  rw [clockGram,clockDeficit_self hd hs ha,sub_zero]

variable [NeZero d]

theorem clockProduct_limit (hd : 2 ≤ d) (μ : Measure (Space d)) (z : Space d)
    (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n => clockProduct μ z a b n (n+1)) refineNat
      (𝓝 (clockGram μ z a b)) := by
  let L := clockRate a b
  let G := fun x => Real.exp (L*x)*clockDefect μ a b x
  let F := fun x => (d:ℝ) + Real.exp (-L*x) *
      (r2 z-d-∫ y in (0:ℝ)..x, G y)
  have hg : Continuous G :=
    (continuous_const.mul continuous_id').rexp.mul (clockDefect_cont μ a b)
  have hF (x : ℝ) : HasDerivAt F (clockSource μ a b x-L*F x) x := by
    have hi := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
    have he := ((hasDerivAt_id' x).const_mul (-L)).exp
    apply ((he.fun_mul (hi.const_sub (r2 z-d))).const_add (d:ℝ)).congr_deriv
    have hx : Real.exp (-L*x) * Real.exp (L*x) = 1 := by
      rw [← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero]
    change _ * _ + Real.exp (-L*x) * (-G x) = _
    dsimp only [G,F,clockDefect]
    unfold L at *
    linear_combination (clockSource μ a b x - (d:ℝ)*clockRate a b)*hx
  have hz (n : ℕ) : clockProduct μ z a b n 0 = F 0 := by
    simp [clockProduct_zero,F]
  have hu := clockEuler_limit (clockRate_pos ha hb) (clockSource_cont μ a b)
    hF hz (clockProduct_step hd μ z a b)
  have he : F 1 = clockGram μ z a b := by
    simp only [F,G,clockGram,clockDeficit,L,mul_one]
    ring
  rwa [he] at hu

#print axioms clockProduct_limit
#print axioms clockDeficit_self

end
end Landau.Sharp
