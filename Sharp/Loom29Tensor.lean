module
public import Sharp.Loom29Power
public import Sharp.Loom29Shape
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Loom

variable {ι Ω Λ : Type*} [Fintype Ω] [Fintype Λ] [DecidableEq ι]
  {n : ℕ} {s h : ℝ}
  {w : Ω → ℝ} {P Q : Ω → Table ι}
/-- No positivity of the weights is needed. They can also represent
a linear functional on a fixed finite-dimensional polynomial space. -/
def aligned (w : Ω → ℝ) (P : Ω → Table ι) : Prop :=
  (∑ u, w u = 1) ∧ ∀ i j, ∑ u, w u*P u i j = 0

def step (s : ℝ) (P Q : Table ι) (i j : ι) :=
  eye i j+s*(P i j+s*Q i j)

def tensor (n : ℕ) (w : Ω → ℝ) (P Q : Ω → Table ι) (s : ℝ) (a b : Slots ι n) :=
  ∑ u, w u * power n (step s (P u) (Q u)) a b

def coeff (n : ℕ) (w : Ω → ℝ) (P Q : Ω → Table ι) (s : ℝ) (a b : Slots ι n) :=
  ∑ u, w u * rest (fun i => eye (a i) (b i))
    (fun i => P u (a i) (b i)) (fun i => Q u (a i) (b i)) s Finset.univ.toList

def leading (n : ℕ) (B : Table ι) (C : ι → ι → ι → ι → ℝ) (a b : Slots ι n) :=
  quadratic (fun i => eye (a i) (b i)) (fun i => B (a i) (b i))
    (fun i j => C (a i) (b i) (a j) (b j)) Finset.univ.toList

def meanDrift (w : Ω → ℝ) (Q : Ω → Table ι) (i j : ι) := ∑ u, w u*Q u i j

def squareField (w : Ω → ℝ) (P : Ω → Table ι) (i j k l : ι) :=
  ∑ u, w u*P u i j*P u k l

theorem tensor_eq (n : ℕ) (hw : aligned w P) (Q : Ω → Table ι) (s : ℝ) :
    tensor n w P Q s = eye + s^2 • coeff n w P Q s := by
  funext a b
  have he := full_sum (fun i => eye (a i) (b i)) Finset.univ.toList s w
    (fun u i => P u (a i) (b i)) (fun u i => Q u (a i) (b i))
    hw.1 (fun i => hw.2 _ _)
  simp only [Finset.prod_map_toList] at he
  change tensor n w P Q s a b = eye a b + s^2*coeff n w P Q s a b
  rw [← power_eye n]
  exact he

theorem coeff_zero (n : ℕ) (w : Ω → ℝ) (P Q : Ω → Table ι) :
    coeff n w P Q 0 = leading n (meanDrift w Q) (squareField w P) := by
  funext a b
  exact rest_zero (fun i => eye (a i) (b i)) Finset.univ.toList w
    (fun u i => P u (a i) (b i)) (fun u i => Q u (a i) (b i))

theorem coeff_cont {E : Type*} [TopologicalSpace E] (n : ℕ) (w : Ω → ℝ)
    {R S : E → Ω → Table ι} {z : E → ℝ}
    (hr : ∀ u i j, Continuous fun t => R t u i j)
    (hs : ∀ u i j, Continuous fun t => S t u i j) (hz : Continuous z) :
    Continuous (fun t => coeff n w (R t) (S t) (z t)) := by
  apply continuous_pi fun a => continuous_pi fun b => ?_
  exact continuous_finsetSum _ fun u _ => continuous_const.mul
    (rest_cont (fun i => eye (a i) (b i)) Finset.univ.toList
      (P:=fun t i => R t u (a i) (b i)) (Q:=fun t i => S t u (a i) (b i))
      (fun _ => hr _ _ _) (fun _ => hs _ _ _) hz)

#print axioms tensor_eq
#print axioms coeff_zero
#print axioms coeff_cont

end Loom
end
end Landau.Sharp
