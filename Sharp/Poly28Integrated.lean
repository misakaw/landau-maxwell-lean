module
public import Sharp.Poly28Bill
public import Sharp.Poly28Chain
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

variable {M N p : Space d} {L : Fin d → Space d} {u c : ℝ}

def Matches (L : Fin d → Space d) (M : Space d) (μ : Measure (Space d)) : Prop :=
  ∀ {n} {f : Scalar d}, Poly n f → Integrable (part L M f) μ ∧
    (∫ x, Velocity.backward M f x ∂μ) = ∫ x, part L M f x ∂μ

theorem local_work (hd : 2 ≤ d) (hM : ∀ i, 0 < M i) (hp : ∀ i, 0 < p i)
    (hL : ∀ i, L i i = 0) (N : Space d) (c u : ℝ) (hf : ContDiff ℝ ∞ f) (x : Space d) :
    2*c*(part L M f x - Velocity.backward M f x) ≤
      work M N p (force L p c) c u f x + bill L M N p c u (vSq x) := by
  have he : Velocity.backward M (quad (force L p c)) x =
      driftBill M (force L p c) (vSq x) := quad_L hd M _ x
  unfold work bill
  rw [he]
  unfold vSq
  linear_combination local_bound hd hM hp hL N c u hf x

theorem integrated_work [IsProbabilityMeasure μ] (hd : 2 ≤ d)
    (hs : SecondMoments μ) (hM : ∀ i, 0 < M i) (hp : ∀ i, 0 < p i)
    (hL : ∀ i, L i i = 0) (hm : Matches L M μ)
    (hf : Poly n f) (hb : Integrable (Velocity.backward M f) μ)
    (hw : Integrable (work M N p (force L p c) c u f) μ) :
    0 ≤ (∫ x, work M N p (force L p c) c u f x ∂μ) +
      bill L M N p c u (diagonal μ) := by
  have hi := bill_integral hs L M N p c u
  obtain ⟨h₁,h₂⟩ := hm hf
  have he := integral_mono ((h₁.sub hb).const_mul (2*c)) (hw.add hi.1)
    (local_work hd hM hp hL N c u hf.smooth)
  simp only [Pi.add_apply,Pi.sub_apply] at he
  rw [integral_const_mul,integral_sub h₁ hb,h₂,sub_self,mul_zero,integral_add hw hi.1,
    hi.2] at he
  exact he

#print axioms local_work
#print axioms integrated_work

end Dual

end
end Landau.Sharp
