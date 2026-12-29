module
public import Sharp.March29Target
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace March
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
variable {n : ℕ} {T t : ℝ} {ν : Curve d} {M : ℝ → Space d}
    {W : ℝ → Hot.Form d} {z : Space d} {k : Fin d}
    {f g : Space d → ℝ}
variable {r : ℕ → Grid T} {U V : ℕ → ℕ → Readout d}

/-- Local requirements on the two families of polynomial expectations.
The signed family is normalized to twice the auxiliary functional. -/
structure Scheme (r : ℕ → Grid T) (M : ℝ → Space d) (k : Fin d) (z : Space d)
    (U V : ℕ → ℕ → Readout d) : Prop where
  ordinary : ∀ ⦃n f⦄, Poly (d:=d) n f → ∀ ε, 0 < ε →
    ∀ᶠ m in atTop, ∀ i, i < (r m).size →
      |(U m (i+1)).eval f-(U m i).eval f-
        (r m).dt i * (U m i).eval (Velocity.backward (M ((r m).time i)) f)| ≤
          ε*(r m).dt i
  signed : ∀ ⦃n f⦄, Poly (d:=d) n f → ∀ ε, 0 < ε →
    ∀ᶠ m in atTop, ∀ i, i < (r m).size →
      |(V m (i+1)).eval f-(V m i).eval f-
        (r m).dt i * ((V m i).eval (Velocity.backward (M ((r m).time i)) f) +
          4/order d * (U m i).eval (Hot.twist k z f))| ≤ ε*(r m).dt i

theorem Scheme.joint (h : Scheme r M k z U V) (n : ℕ) :
    Weak r (fun t => coupled n k z (M t)) (fun m i => dualPair n (U m i) (V m i)) := by
  intro p ε he
  filter_upwards [h.ordinary (trial_poly p.1) _ (half_pos he),
    h.signed (trial_poly p.2) _ (half_pos he)] with m hm hn
  intro i hi
  rw [dualPair_generator,dualPair_eval,dualPair_eval]
  have hu := hm i hi
  have hv := hn i hi
  rw [abs_le] at hu hv ⊢
  constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2]

structure Start (μ : Measure (Space d))
    (U V : ℕ → ℕ → Readout d) : Prop where
  ok : ∀ᶠ m in atTop, ∀ ⦃n f⦄, Poly (d:=d) n f →
    (U m 0).eval f = (∫ x, f x ∂μ) ∧ (V m 0).eval f = 0

theorem Start.joint (h : Start (ν 0) U V) (hν : Law M ν)
    (hW : Hot.Equation W M ν k (fun _ => z) 0 T) (n : ℕ) :
    ∀ᶠ m in atTop, dualPair n (U m 0) (V m 0) = target hν n W 0 := by
  filter_upwards [h.ok] with m hm
  apply LinearMap.ext
  intro p
  rw [target_value _ le_rfl,dualPair_eval,(hm (trial_poly p.1)).1,
    (hm (trial_poly p.2)).2,hW.start,LinearMap.zero_apply,mul_zero]

#print axioms Scheme.joint
#print axioms Start.joint

end March
end
end Landau.Sharp
