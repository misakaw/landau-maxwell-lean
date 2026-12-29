module
public import Sharp.Recursion29Linear
public import Mathlib.Algebra.BigOperators.Fin
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Moment

open Loom (Row Slots atWord)
open Recursion (Linear)
open scoped BigOperators
variable {ι α β : Type*} {n m : ℕ} {ξ : ℝ}

abbrev Series (ι : Type*) := ∀ n : ℕ, Slots ι n → ℝ
abbrev Integral (ι : Type*) := (Row ι → ℝ) → ℝ
abbrev Test (ι : Type*) := ℝ → Row ι → ℝ
abbrev Read (ι : Type*) := Series ι → ℝ

def twist (V : Series ι) (n : ℕ) (s : Slots ι n) : Series ι :=
  fun m t => V (n+m) (Fin.append s t)

def combine (P Q : Read ι) : Read ι :=
  fun V => Q (fun n s => P (twist V n s))

def monomial (s : Slots ι n) (x : Row ι) := atWord n x s

theorem monomial_append (s : Slots ι n) (t : Slots ι m) (x : Row ι) :
    monomial s x * monomial t x = monomial (Fin.append s t) x := by
  simp only [monomial,atWord,Fin.prod_univ_add,Fin.append_left,Fin.append_right]

def Tracks (K : ℕ → Integral ι) (V : Series ι) :=
  ∀ n, ∀ s : Slots ι n, Tendsto (fun j => K j (monomial s)) atTop (𝓝 (V n s))

/-- Linear testing can use a signed law, in particular a difference of
expectations. Coefficients of the test are allowed to vary with the parameter. -/
structure Computes (ξ : ℝ) (f : Test ι) (P : Read ι) : Prop where
  zero : P 0 = 0
  limit : ∀ {K : ℕ → Integral ι} {V : Series ι} {a : ℕ → ℝ},
    (∀ j, Linear (K j)) → Tracks K V → Tendsto a atTop (𝓝 ξ) →
    Tendsto (fun j => K j (f (a j))) atTop (𝓝 (P V))

def multiply (K : Integral ι) (v : Row ι → ℝ) : Integral ι :=
  fun w => K (fun x => w x*v x)

theorem multiply_linear {U : Integral ι} (hu : Linear U) (v : Row ι → ℝ) :
    Linear (multiply U v) := by
  constructor
  · intro a b
    unfold multiply
    simp only [Pi.add_apply,add_mul]
    exact hu.add (fun x => a x*v x) (fun x => b x*v x)
  intro t a
  unfold multiply
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]
  exact hu.scale t (fun x => a x*v x)


variable {V : Series ι} {K : ℕ → Integral ι} {a : ℕ → ℝ}
    {f g : Test ι} {P Q : Read ι}

theorem Tracks.twist (hv : Tracks K V) (s : Slots ι n) :
    Tracks (fun j => multiply (K j) (monomial s)) (Moment.twist V n s) := by
  intro m t
  simp only [multiply,mul_comm (monomial t _),monomial_append]
  exact hv _ _

theorem Computes.mul (hf : Computes ξ f P) (hg : Computes ξ g Q) :
    Computes ξ (fun t x => f t x*g t x) (combine P Q) := by
  constructor
  · have he : (fun n s => P (twist 0 n s)) = (0 : Series ι) :=
      funext fun _ => funext fun _ => hf.zero
    exact (congrArg Q he).trans hg.zero
  intro K V a hk hv ha
  let W : Series ι := fun n s => P (twist V n s)
  have hh : Tracks (fun j => multiply (K j) (f (a j))) W := by
    intro n s
    have hr := hf.limit (fun j => multiply_linear (hk j) (monomial s)) (hv.twist s) ha
    simpa only [multiply,mul_comm (monomial s _),W] using hr
  have hm := hg.limit (fun j => multiply_linear (hk j) (f (a j))) hh ha
  simpa only [multiply,mul_comm (g _ _),combine,W] using hm

#print axioms Computes.mul

end Moment
end
end Landau.Sharp
