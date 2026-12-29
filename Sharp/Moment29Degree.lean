module
public import Sharp.Moment29Read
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
variable {V : Series ι} {K : ℕ → Integral ι} {a : ℕ → ℝ}
    {f g : Test ι} {P Q : Read ι}

/-- A read depends only on the indicated degrees, even on arbitrary
formal tensors that need not be moments of a law. -/
def Degree (n : ℕ) (P : Read ι) : Prop :=
  ∀ ⦃V W : Series ι⦄, (∀ m, m ≤ n → ∀ s, V m s = W m s) → P V = P W

theorem Degree.mono (hp : Degree n P) (hn : n ≤ m) : Degree m P :=
  fun _ _ hv => hp fun r hr => hv r (hr.trans hn)

theorem Degree.mul (hp : Degree n P) (hq : Degree m Q) : Degree (n+m) (combine P Q) := by
  intro V W hv
  exact hq (V:=fun r s => P (twist V r s)) (W:=fun r s => P (twist W r s))
    fun r hr s => hp (V:=twist V r s) (W:=twist W r s)
      fun q hq t => hv (r+q) (by omega) (Fin.append s t)

theorem Degree.sum {F : α → Read ι} (s : Finset α) (hf : ∀ i, Degree n (F i)) :
    Degree n (fun V => ∑ i ∈ s, F i V) :=
  fun _ _ hv => Finset.sum_congr rfl fun i _ => hf i hv

theorem Degree.coord (i : ι) : Degree 1 (fun V => V 1 (fun _ => i)) :=
  fun _ _ h => h 1 le_rfl _

theorem Degree.one (ι : Type*) : Degree 0 (fun V : Series ι => V 0 Fin.elim0) :=
  fun _ _ h => h 0 le_rfl _

theorem Degree.left (hp : Degree n P) (c : ℝ) : Degree n (fun V => c*P V) :=
  fun _ _ h => congrArg (c * ·) (hp h)

theorem Degree.div (hp : Degree n P) (c : ℝ) : Degree n (fun V => P V/c) :=
  fun _ _ h => congrArg (· / c) (hp h)

theorem Degree.minus (hp : Degree n P) (hq : Degree n Q) :
    Degree n (fun V => P V-Q V) :=
  fun _ _ h => congrArg₂ (· - ·) (hp h) (hq h)

def truncate (n : ℕ) (V : Series ι) : Series ι :=
  fun m => if m ≤ n then V m else 0

theorem Degree.truncate_eq (hp : Degree n P) (V : Series ι) :
    P (truncate n V) = P V := by
  apply hp
  intro m hm s
  rw [truncate,ite_eq_left hm]

#print axioms Degree.mul
#print axioms Degree.truncate_eq

end Moment
end
end Landau.Sharp
