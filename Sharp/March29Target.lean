module
public import Sharp.March29Readout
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
variable (hν : Law M ν)

/-- The target pairs tests against the tagged law and twice the unique
signed perturbation on polynomials. Negative times play no role. -/
def target (n : ℕ) (W : ℝ → Hot.Form d) (s : ℝ) : Test d n →ₗ[ℝ] ℝ :=
  if hs : 0 ≤ s then dualPair n (Readout.fromLaw hν s hs) (Readout.fromForm (W s))
  else 0

theorem target_value (ht : 0 ≤ t) (p : Test d n) :
    target hν n W t p = (∫ x, p.1.val x ∂ν t) + 2*W t p.2.val := by
  rw [target,dite_eq_left ht]
  rfl

theorem target_cont (hW : Hot.Equation W M ν k (fun _ => z) 0 T) (p : Test d n) :
    ContinuousOn (fun s => target hν n W s p) (Icc 0 T) := by
  refine ContinuousOn.congr (((hν.continuous (trial_poly p.1)).mono
    (show Icc 0 T ⊆ Ici 0 from fun _ hs => hs.1)).add
      ((continuousOn_const (c := (2:ℝ))).mul (hW.cont (trial_poly p.2)))) ?_
  intro s hs
  exact target_value hν hs.1 _

theorem target_deriv (hW : Hot.Equation W M ν k (fun _ => z) 0 T) (p : Test d n)
    (s : ℝ) (hs : s ∈ Ioc 0 T) :
    HasDerivAt (fun t => target hν n W t p)
      (target hν n W s (coupled n k z (M s) p)) s := by
  obtain ⟨V,hV,hr⟩ := hW.evolution s hs
  have hd := (hν.derivative (trial_poly p.1) s hs.1).add ((hV (trial_poly p.2)).const_mul 2)
  have he : target hν n W s (coupled n k z (M s) p) =
      (∫ v, Velocity.backward (M s) p.1.val v ∂ν s)+2*V p.2.val := by
    rw [target,dite_eq_left hs.1.le,dualPair_generator,hr (trial_poly p.2)]
    simp only [Readout.fromLaw,Readout.fromForm,Pi.zero_apply,zero_mul,add_zero]
    ring
  rw [he]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hs.1] with t ht
  exact target_value hν ht.le p

#print axioms target_deriv

end March
end
end Landau.Sharp
