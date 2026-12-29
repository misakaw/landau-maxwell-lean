module
public import Sharp.LatticeFlow29Projection
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace LatticeFlow

open Loom (Row Slots Table quadratic atWord applyTo first rest eye drift pair)
variable {Ω ι κ σ τ : Type} [Fintype ι] [Fintype σ] [Fintype τ]
  [Fintype κ] [DecidableEq κ] {n : ℕ} {t : ℝ}
  {Y : Motion Ω σ} {x : ι → Ω} {X : ℝ → Ω → Row κ}
  {V : Submodule ℝ (Ω → ℝ)} {W : ℝ → ι → ℝ} {x₀ : Ω}
  {P Q : τ → Table κ} {w : τ → ℝ}

def tensor (x : ι → Ω) (W : ℝ → ι → ℝ) (X : ℝ → Ω → Row κ)
    (n : ℕ) (t : ℝ) : Row (Slots κ n) :=
  fun a => avg x W t (fun y => atWord n (X t y) a)

theorem Match.equation (h : Match Y w P Q X t) (l : Law V Y x₀ x W) (ht : t ∈ Icc (0:ℝ) 1)
    (hp : ∀ a, (fun y => atWord n (X t y) a) ∈ V) :
    HasDerivAt (tensor x W X n) (op n w P Q (tensor x W X n t)) t := by
  obtain ⟨R,B,D,hc,hd,hb,hr⟩ := h
  apply hasDerivAt_pi.mpr
  intro a
  let A (y : Ω) := fun i => X t y (a i)
  let F (y : Ω) := first (A y) (fun i => D y (a i)) Finset.univ.toList
  have hf (y : Ω) :
      HasDerivAt (fun s => atWord n (X s y) a) (F y) t :=
    deriv_prod fun i => hd y (a i)
  have hg := l.move (F:=fun s y => atWord n (X s y) a) ht (hp a)
    (Generates.word (z:=X t) (R:=R) (B:=B) hc a) hf
  have he (y : Ω) :
      quadratic (A y)
          (drift Y.weight (fun u i => B y u (a i))) (pair Y.weight (fun u i => R y u (a i)))
          Finset.univ.toList + F y =
        op n w P Q (atWord n (X t y)) a := by
    rw [operator_eq]
    have hj : drift w (fun u i => applyTo (Q u) (X t y) (a i)) =
        fun i => drift Y.weight (fun u i => B y u (a i)) i + D y (a i) :=
      funext fun i => hb y (a i)
    have hk : pair w (fun u i => applyTo (P u) (X t y) (a i)) =
        pair Y.weight (fun u i => R y u (a i)) :=
      funext fun i => funext fun j => hr y (a i) (a j)
    rw [hj,hk,quadratic_add]
  have hev := congrFun (avg_action (x:=x) (W:=W) (t:=t)
    (Loom.leading n (Loom.meanDrift w Q) (Loom.squareField w P))
    (fun y => atWord n (X t y))) a
  change avg x W t (fun y => op n w P Q (atWord n (X t y)) a) =
    op n w P Q (tensor x W X n t) a at hev
  change HasDerivAt (fun s => avg x W s (fun y => atWord n (X s y) a))
    (op n w P Q (tensor x W X n t) a) t
  rw [← hev]
  simp_rw [← he]
  exact hg

omit [Fintype κ] [DecidableEq κ] in
theorem Law.tensor_cont (l : Law V Y x₀ x W) (hX : ∀ y i, Continuous (fun s => X s y i)) :
    Continuous (tensor x W X n) := by
  apply continuous_pi
  intro a
  exact l.continuous (F:=fun s y => atWord n (X s y) a)
    fun y => continuous_finsetProd _ fun i _ => hX y (a i)

omit [Fintype κ] [DecidableEq κ] in
theorem Law.tensor_start (l : Law V Y x₀ x W)
    (hp : ∀ a, (fun y => atWord n (X 0 y) a) ∈ V) :
    tensor x W X n 0 = atWord n (X 0 x₀) :=
  funext fun a => l.start (hp a)

#print axioms Match.equation

end LatticeFlow
end
end Landau.Sharp
