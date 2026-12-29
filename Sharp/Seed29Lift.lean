module
public import Sharp.Seed29Contract
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Seed
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open March (Readout)
open Flex (Mat)
open scoped Matrix
variable {n m : ℕ} {f g : Space d → ℝ} {U : Readout d}
    {A B Q : Mat d} {Y a : Space d} {i j k : Fin d}

abbrev Point (d : ℕ) := Space d × (Fin d → Fin d → ℝ)

def point (Y : Space d) (Q : Mat d) : Point d := (Y,fun i j => Q i j)

structure Evolves (y : ℝ → Space d) (q : ℝ → Mat d)
    (A : Mat d) (a : Space d) (t : ℝ) : Prop where
  mean : ∀ i, HasDerivAt (fun s => y s i) (flowY A (y t) i) t
  cov : ∀ i j, HasDerivAt (fun s => q s i j) (flowQ A a (q t) i j) t

/-- A smooth extension to all means and covariance entries, independent
of existence of a Lebesgue density. The derivative is required only at
points with a Wick functional and only along the displayed velocities. -/
structure Represents (F : Point d → ℝ) (f : Space d → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ F
  value : ∀ {U : Readout d} {Y : Space d} {Q : Mat d}, Wick U Y Q →
    F (point Y Q) = U.eval f
  derivative : ∀ {U : Readout d} {y : ℝ → Space d} {q : ℝ → Mat d} {A a t},
    Wick U (y t) (q t) → Evolves y q A a t →
      HasDerivAt (fun s => F (point (y s) (q s))) (U.eval (gen A a f)) t

variable {F G : Point d → ℝ}

theorem Represents.const (c : ℝ) :
    Represents (fun _ : Point d => c) (fun _ => c) := by
  refine ⟨contDiff_const,fun h => (h.const _).symm,?_⟩
  intro U y q A a t hW hE
  have he : gen A a (fun _ => c) = fun _ => 0 := by
    have hd (j : Fin d) : D j (fun _ : Space d => c) = fun _ => 0 :=
      funext fun x => D_const j x c
    funext x
    simp [gen,heat,hd,D_const]
  rw [he,U.zero]
  exact hasDerivAt_const _ _

theorem Represents.add (h : Represents F f) (k : Represents G g)
    (hf : Poly n f) (hg : Poly n g) :
    Represents (fun x => F x + G x) (fun x => f x + g x) := by
  refine ⟨h.smooth.add k.smooth,?_,?_⟩
  · intro U Y Q hw
    rw [U.add hf hg,h.value hw,k.value hw]
  intro U y q A a t hw he
  rw [gen_add A a hf hg,U.add (gen_poly A a hf) (gen_poly A a hg)]
  exact (h.derivative hw he).add (k.derivative hw he)

theorem Represents.mul (h : Represents F f) (hf : Poly n f) (c : ℝ) :
    Represents (fun x => c*F x) (fun x => c*f x) := by
  refine ⟨contDiff_const.mul h.smooth,?_,?_⟩
  · intro U Y Q hw
    rw [U.mul hf,h.value hw]
  intro U y q A a t hw he
  rw [gen_mul A a hf,U.mul (gen_poly A a hf)]
  exact (h.derivative hw he).const_mul c

#print axioms Represents.add
#print axioms Represents.mul

end Seed
end
end Landau.Sharp
