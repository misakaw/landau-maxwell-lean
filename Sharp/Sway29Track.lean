module
public import Sharp.Sway29Differential
public import Sharp.Sway29Square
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

variable {c L x : ℝ} {M : Space d} {j : Fin d}

theorem action_scale (w : Fin n → ℝ) (C : Fin n → (Mat d))
    (Y V : Fin n → Space d) (a : ℝ) :
    action w C Y (a • V) = a*action w C Y V := by
  unfold action
  rw [← integral_const_mul]
  congr 1
  funext X
  simp only [firstTermD,numerator,dotD,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A finite Gaussian mixture observed in a moving coordinate frame.
The prior weights and the scalar motion are independent of the parameter. -/
structure Track (n d : ℕ) where
  w : Fin n → ℝ
  C : ℝ → Fin n → (Mat d)
  P : ℝ → Fin n → (Mat d)
  Y : ℝ → Fin n → Space d
  V : ℝ → Fin n → Space d
  H : Fin n → ℝ

namespace Track
variable (R : Track n d)

def value (j : Fin d) (x : ℝ) :=
  action R.w (R.C x) (R.Y x) (aim j R.H)

def slope (j : Fin d) (x : ℝ) :=
  feedback R.w (R.C x) (R.Y x) (aim j R.H) (R.V x) (R.P x)

def rate (x : ℝ) := cost R.w (R.C x) (R.V x) (R.P x)

structure Smooth (M : Space d) (x : ℝ) : Prop where
  proper : Proper R.w (R.C x)
  symm : ∀ i, (R.P x i).IsSymm
  cov : ∀ i, HasMatDerivAt (fun z => R.C z i) (boostMat M (R.C x i) (R.P x i)) x
  mean : ∀ i, HasPointDerivAt (fun z => R.Y z i) (boostVec M (R.Y x i) (R.V x i)) x
  dcov : ∀ i j k, ContinuousAt (fun z => R.P z i j k) x
  dmean : ∀ i j, ContinuousAt (fun z => R.V z i j) x

structure BoundedAt (j : Fin d) (M : Space d) (c L x : ℝ) : Prop where
  smooth : ∀ᶠ r in 𝓝 x, R.Smooth M r
  precision : ∀ i, (R.C x i)⁻¹ j j ≤ c
  second : ∑ i, R.w i * (R.H i)^2 ≤ L
  fourth : ∑ i, R.w i * (R.H i)^4 ≤ 3*L^2

variable {R}

theorem Smooth.frame (hr : R.Smooth M x) (j : Fin d) :
    FrameAt R.w M R.C R.P R.Y R.V (fun _ => aim j R.H)
      (fun _ => (-M j) • aim j R.H) x := by
  refine ⟨hr.proper,hr.symm,hr.cov,hr.mean,?_,hr.dcov,hr.dmean,fun _ _ => continuousAt_const⟩
  intro i k
  have he : boostVec M (aim j R.H i) (((-M j) • aim j R.H) i) k = 0 := by
    by_cases h : j=k
    · subst k
      simp [boostVec,aim]
    simp [boostVec,aim,h]
  rw [he]
  exact hasDerivAt_const _ _

theorem BoundedAt.deriv (h : R.BoundedAt j M c L x) :
    HasDerivAt (R.value j) (R.slope j x-M j*R.value j x) x := by
  have hh := action_derivative (h.smooth.mono fun _ hr => hr.frame j)
  rw [action_scale,neg_mul,add_comm,← sub_eq_add_neg] at hh
  exact hh

theorem BoundedAt.estimates (h : R.BoundedAt j M c L x) (hc : 0 < c) (hl : 0 ≤ L) :
    0 ≤ R.rate x ∧ (R.slope j x)^2 ≤ R.rate x*(2*c*L) := by
  have hu := h.smooth.self_of_nhds
  refine ⟨?_,hu.proper.axial (R.Y x) (R.V x) hu.symm j R.H h.precision
    hc hl h.second h.fourth⟩
  unfold rate
  rw [← (hu.proper.cost_mean (R.Y x) (R.V x) hu.symm).value]
  exact integral_nonneg fun X => Finset.sum_nonneg fun i _ =>
    mul_nonneg (hu.proper.wt i) (mul_nonneg (normal_pos (hu.proper.spd i) _ _).le (sq_nonneg _))

end Track

#print axioms Track.BoundedAt.deriv
#print axioms Track.BoundedAt.estimates

end Sway
end
end Landau.Sharp
