module
public import Sharp.Branch29Mesh
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Branch
variable {d : ℕ}

open scoped BigOperators
open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open March (Readout Grid)
open Stage Roll
variable {T r c h : ℝ} {x z : Space d} {k : Fin d} {i n : ℕ}
  {M : ℝ → Space d} {f : Space d → ℝ}
open Glide (Packet)
open Seed (Wick)

variable {α : Type*} [Fintype α]

def enumerate (α : Type*) [Fintype α] := (Fintype.equivFin α).symm

def collect (p : α → Node d) : Packet d where
  size := Fintype.card α
  w _ := (Fintype.card α : ℝ)⁻¹
  Q i := (p (enumerate α i)).1.Q
  Y i := (p (enumerate α i)).1.m
  H i := (p (enumerate α i)).2

theorem uniform (F : α → ℝ) :
    (∑ i, (Fintype.card α : ℝ)⁻¹*F (enumerate α i)) = 𝔼 a, F a := by
  rw [← Finset.mul_sum,Fintype.expect_eq_sum_div_card,div_eq_inv_mul]
  exact congrArg (_ * ·) (Fintype.sum_equiv (enumerate α) _ _ (fun _ => rfl))

variable (p : α → Node d)

theorem collect_wt : ∀ i, 0 ≤ (collect p).w i := by
  intro i
  dsimp [collect]
  positivity

theorem collect_tot [Nonempty α] : ∑ i, (collect p).w i = 1 := by
  change (∑ _i : Fin (Fintype.card α), (Fintype.card α : ℝ)⁻¹) = 1
  simpa only [mul_one,Fintype.expect_const] using (uniform (fun _ : α => 1))

theorem collect_proper [Nonempty α] (hp : ∀ a, (p a).1.Q.PosDef) :
    Sway.Proper (collect p).w (collect p).Q :=
  ⟨collect_wt p,collect_tot p,fun i => hp (enumerate α i)⟩

theorem collect_moment (m : ℕ) :
    ∑ i, (collect p).w i * ((collect p).H i)^m = 𝔼 a, (p a).2^m :=
  uniform (fun a => (p a).2^m)

theorem collect_read [Nonempty α] (hp : ∀ a, (p a).1.Q.PosDef) (hf : Poly n f) :
    (𝔼 a, (p a).1.out.eval f) = (∫ x, f x ∂(collect p).prob) ∧
    (𝔼 a, (p a).2*(p a).1.out.eval f) = (collect p).signed f := by
  let V := fun i => (p (enumerate α i)).1.out
  have hw : ∀ i, Wick (V i) ((collect p).Y i) ((collect p).Q i) :=
    fun i => (show Ready _ from Or.inr (hp (enumerate α i))).wick _
  have hs := collect_proper p hp
  constructor
  · rw [← Seed.mixture_law (P:=collect p) hs hw hf]
    exact (uniform (fun a => (p a).1.out.eval f)).symm
  rw [← Seed.mixture_signed (P:=collect p) hs hw hf]
  change _ = ∑ i, ((collect p).w i * (collect p).H i)*(V i).eval f
  simp only [mul_assoc]
  exact (uniform (fun a => (p a).2*(p a).1.out.eval f)).symm

#print axioms collect_proper
#print axioms collect_read

end Branch
end
end Landau.Sharp
