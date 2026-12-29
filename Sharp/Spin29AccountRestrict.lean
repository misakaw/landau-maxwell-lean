module
public import Sharp.Coupon28Debit
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Turn

theorem compare_at {d : ℕ} {A : Scheme d} {ν : Curve d}
    {i j : Fin d} {T t : ℝ} {K : ℝ → ℝ} {n : ℕ} {f : Scalar d}
    (h : A.Valid T) (ht : 0 ≤ t) (htT : t ≤ T)
    (hl : Law A.M ν) (hv : ∀ s, 0 ≤ s → IsProbabilityMeasure (ν s))
    (hne : i ≠ j) (hc : Account A ν i j T K) (r : ℝ) (hf : Poly n f) :
    0 ≤ control A ν i j K r t f := by
  exact compare (restrict h htT) ht hl hv hne (truncate hc htT) r hf

theorem first_control_at {d : ℕ} {A : Scheme d} {ν : Curve d}
    {i j : Fin d} {T t : ℝ} {K : ℝ → ℝ} {n : ℕ} {f : Scalar d}
    (h : A.Valid T) (ht : 0 ≤ t) (htT : t ≤ T)
    (hl : Law A.M ν) (hv : ∀ s, 0 ≤ s → IsProbabilityMeasure (ν s))
    (hne : i ≠ j) (hc : Account A ν i j T K) (r : ℝ) (hf : Poly n f) :
    0 ≤ r^2*K t +
      (∫ x, dirichlet (A.p t) f x ∂ν t) -
      2*r*(∫ x, rot i j f x ∂ν t) := by
  have hcmp := compare_at h ht htT hl hv hne hc r hf
  change 0 ≤ r^2*K t + ∫ x, test (A.p t) i j r f x ∂ν t at hcmp
  have hd : Integrable (fun x => dirichlet (A.p t) f x) (ν t) := by
    let hdpoly : Poly (n*2) (dirichlet (A.p t) f) :=
      Poly.sum (F:=fun k x => (1/A.p t k)*(D k f x)^2) Finset.univ fun k _ =>
        ((hf.dx k).pow 2).smul _
    exact hl.integrable hdpoly t ht
  have hr : Integrable (rot i j f) (ν t) := hl.integrable (hf.spin i j) t ht
  unfold Turn.test at hcmp
  rw [integral_sub hd (hr.const_mul (2*r)), integral_const_mul] at hcmp
  linarith [hcmp]

end Turn
end Dual
end
end Landau.Sharp
