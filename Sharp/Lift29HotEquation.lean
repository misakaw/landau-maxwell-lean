module
public import Sharp.Lift29HotWeight
public import Sharp.Lift29HotTwist
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat
namespace Hot
open Turn
variable {d n m : ℕ} {x z M p : Space d} {f g : Scalar d} {i j k : Fin d}
  {ν : Curve d} {μ : Measure (Space d)} {t s a b T r P l c v u : ℝ}

variable {W : ℝ → Form d} {M' : ℝ → Space d} {F : ℝ → Scalar d} {S : Set ℝ}

theorem form_add (w : Form d) (f g : Scalar d) :
    w (fun x => f x + g x) = w f + w g := map_add w f g

theorem form_mul (w : Form d) (a : ℝ) (f : Scalar d) :
    w (fun x => a * f x) = a * w f := map_smul w a f

theorem continuous_form (hw : ∀ {n : ℕ} {f : Scalar d}, Poly n f →
    ContinuousOn (fun s => W s f) S)
    (hf : Jet S t F f) (ht : t ∈ S) :
    ContinuousWithinAt (fun s => W s (F s)) S t := by
  induction hf with
  | term h p =>
    simp_rw [form_mul]
    exact h.continuousWithinAt.mul (hw p t ht)
  | add _ _ ih ig =>
    simp_rw [form_add]
    exact ih.add ig

theorem form_deriv {V : Form d} (hw : ∀ {n : ℕ} {f : Scalar d}, Poly n f →
    HasDerivAt (fun s => W s f) (V f) t)
    (hf : Jet S t F f) :
    HasDerivWithinAt (fun s => W s (F s)) (W t f + V (F t)) S t := by
  induction hf with
  | @term c a n f h p =>
    simp_rw [form_mul]
    exact h.mul (hw p).hasDerivWithinAt
  | add _ _ ih ig =>
    simp_rw [form_add]
    convert ih.add ig using 1
    ring

/-- Weak differential identity for a scalar weight sharing only the
hot-cold part of the angular diffusion. The vector z may vary in time. -/
structure Equation (W : ℝ → Form d) (M : ℝ → Space d) (ν : Curve d) (k : Fin d)
    (z : ℝ → Space d) (b : ℝ → ℝ) (T : ℝ) : Prop where
  start : W 0 = 0
  cont : ∀ {n : ℕ} {f : Scalar d}, Poly n f → ContinuousOn (fun s => W s f) (Icc 0 T)
  evolution : ∀ t ∈ Ioc 0 T, ∃ V : Form d,
    (∀ {n : ℕ} {f : Scalar d}, Poly n f → HasDerivAt (fun s => W s f) (V f) t) ∧
    ∀ {n : ℕ} {f : Scalar d}, Poly n f →
      V f = W t (Velocity.backward (M t) f) + b t*W t f +
        2/order d*(∫ x, twist k (z t) f x ∂ν t)

theorem Equation.move {z : ℝ → Space d} {b : ℝ → ℝ}
    (h : Equation W M' ν k z b T) (ht : t ∈ Ioc 0 T)
    (hf : Change (M' t) S t F g) :
    HasDerivWithinAt (fun s => W s (F s))
      (W t g + b t*W t (F t) + 2/order d*(∫ x, twist k (z t) (F t) x ∂ν t)) S t := by
  obtain ⟨f,hf,he⟩ := hf
  obtain ⟨V,hv,hr⟩ := h.evolution _ ht
  have hh := form_deriv hv hf
  rw [hr (hf.poly t).choose_spec,← add_assoc,← add_assoc,← map_add,
    show f + Velocity.backward (M' t) (F t) = g from funext he] at hh
  exact hh

#print axioms Equation.move

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
