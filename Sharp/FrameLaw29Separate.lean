module
public import Sharp.Pearl29Wick
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace FrameLaw
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open March (Readout Grid)
open Flex (Mat)
open scoped Matrix BigOperators
variable {k : Fin d} {n m : ℕ} {p q : Space d → ℝ}
    {f g : Mat d → Space d → ℝ} {A : Mat d} {U V : Readout d}
    {T δ ξ v : ℝ} {G : ℕ → Grid T} {ν : Measure (Space d)}

/-- A finite sum of products of continuous coefficients in the frame
and ordinary polynomials in the observation. Each term may have its own finite degree. -/
inductive Separated : (Mat d → Space d → ℝ) → Prop
  | pure {b : Mat d → ℝ} {a : Space d → ℝ} {n : ℕ}
      (hb : Continuous b) (ha : Poly n a) :
      Separated (fun O x => b O*a x)
  | add {u v : Mat d → Space d → ℝ} :
      Separated u → Separated v → Separated (fun O x => u O x + v O x)

theorem Separated.fixed (hp : Poly n p) : Separated (fun _ x => p x) := by
  simpa only [one_mul] using
    (Separated.pure (b:=fun _ => 1) continuous_const hp)

theorem Separated.mul (hf : Separated f) (hg : Separated g) :
    Separated (fun O x => f O x*g O x) := by
  induction hf with
  | add _ _ hi hj => simpa only [add_mul] using hi.add hj
  | @pure b a n hb ha =>
    induction hg with
    | add _ _ hi hj => simpa only [mul_add] using hi.add hj
    | @pure b' a' m hb' ha' =>
      have he : (fun O x => b O*a x*(b' O*a' x)) =
          (fun O x => b O*b' O*(a x*a' x)) := funext fun O => funext fun x => by ring
      rw [he]
      exact Separated.pure (hb.mul hb') (ha.mul ha')

theorem Separated.smul (hf : Separated f) (c : ℝ) :
    Separated (fun O x => c*f O x) :=
  (Separated.fixed (Poly.const 0 c)).mul hf

theorem Separated.total {ι : Type*} [Fintype ι] {F : ι → Mat d → Space d → ℝ}
    (hF : ∀ i, Separated (F i)) : Separated (fun O x => ∑ i, F i O x) := by
  classical
  suffices ∀ s : Finset ι, Separated (fun O x => ∑ i ∈ s, F i O x) from this _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Separated.fixed (Poly.const 0 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hF i).add ih

theorem Separated.rotated (hp : Poly n p) : Separated (fun O x => p (O *ᵥ x)) := by
  induction hp with
  | const n a => exact Separated.fixed (Poly.const n a)
  | add _ _ hi hj => exact hi.add hj
  | smul a _ hi => exact hi.smul a
  | step _ hi => exact hi
  | coord i _ hi =>
    have hx : Separated (fun O x => (O *ᵥ x) i) :=
      Separated.total (F:=fun j O x => O i j*x j)
        fun j => Separated.pure (by fun_prop) (Poly.variable j)
    exact hx.mul hi

theorem Separated.mismatch (hp : Poly n p) (hq : Poly m q) :
    Separated (fun O x => (p (O *ᵥ x)-q x)^2) := by
  have hs := (Separated.rotated hp).add ((Separated.fixed hq).smul (-1))
  simpa only [sq,neg_one_mul,sub_eq_add_neg] using hs.mul hs

theorem Separated.poly (hf : Separated f) : ∃ n, ∀ O, Poly n (f O) := by
  induction hf with
  | @pure b a n _ ha => exact ⟨n,fun _ => ha.smul _⟩
  | add _ _ hi hj =>
    obtain ⟨n,hn⟩ := hi
    obtain ⟨m,hm⟩ := hj
    exact ⟨max n m,fun O =>
      ((hn O).mono (le_max_left _ _)).add ((hm O).mono (le_max_right _ _))⟩

#print axioms Separated.mismatch
#print axioms Separated.poly

end FrameLaw
end
end Landau.Sharp
