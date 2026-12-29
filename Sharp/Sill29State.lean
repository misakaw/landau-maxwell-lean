module
public import Sharp.LatticeFlow29Poly
public import Mathlib.Tactic.DeriveFintype
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Sill

open LatticeFlow (Bounded Coeff Motion Expansion Regular poly)
variable {q : ℕ} {i j u : Fin q} {a b c t : ℝ}
/-- Initial hot amplitude is a parameter. The two cold arrays store
a symmetric deficit and its first variation with respect to the
terminal clock. -/
structure State (q : ℕ) where
  F : ℝ
  H : ℝ
  G : Fin q → ℝ
  J : Fin q → ℝ
  R : Fin q → ℝ
  U : Fin q → ℝ
  C : Fin q → Fin q → ℝ
  D : Fin q → Fin q → ℝ
  cSymm : ∀ i j, C i j = C j i
  dSymm : ∀ i j, D i j = D j i

inductive Coord (q : ℕ)
  | F
  | H
  | G (i : Fin q)
  | J (i : Fin q)
  | R (i : Fin q)
  | U (i : Fin q)
  | C (i j : Fin q)
  | D (i j : Fin q)
  deriving DecidableEq, Fintype

def view (p : Coord q) (x : State q) : ℝ :=
  match p with
  | .F => x.F
  | .H => x.H
  | .G i => x.G i
  | .J i => x.J i
  | .R i => x.R i
  | .U i => x.U i
  | .C i j => x.C i j
  | .D i j => x.D i j

def start (z : Fin q → ℝ) : State q :=
  ⟨0,0,z,0,0,0,0,0,fun _ _ => rfl,fun _ _ => rfl⟩

def tr (m : Fin q → Fin q → ℝ) := ∑ i, m i i

theorem deg_trC : Bounded view 1 (fun x : State q => tr x.C) :=
  Bounded.sum (F:=fun (i : Fin q) (x : State q) => x.C i i) Finset.univ fun i => Bounded.letter_mem view (.C i i)

theorem deg_trD : Bounded view 1 (fun x : State q => tr x.D) :=
  Bounded.sum (F:=fun (i : Fin q) (x : State q) => x.D i i) Finset.univ fun i => Bounded.letter_mem view (.D i i)

structure Data where
  S : ℝ
  B : ℝ
  B₁ : ℝ
  L : ℝ
  L₁ : ℝ
  H : ℝ
  H₁ : ℝ

def diag (i j : Fin q) : ℝ := if i=j then 1 else 0

theorem diag_symm (i j : Fin q) : diag i j = diag j i := by
  simp only [diag,eq_comm]

def edge (m : Fin q → ℝ) (u i j : Fin q) :=
  diag i u*m j + diag j u*m i

theorem edge_symm (m : Fin q → ℝ) (u i j : Fin q) : edge m u i j = edge m u j i :=
  add_comm _ _

def gap (d : Data) (x : State q) := d.H-d.L*tr x.C
def slope (d : Data) (x : State q) := d.H₁-d.L₁*tr x.C-d.L*tr x.D

def delta (a b c t : ℝ) := a+t*b+t^2*c

def step (d : Data) (a : ℝ) (x : State q) (u : Fin q) (t : ℝ) : State q where
  F := delta x.F (d.B*x.G u) 0 t
  H := delta x.H (d.B₁*x.G u+d.B*x.J u) 0 t
  G i := delta (x.G i) (-(a+d.S*x.F)*diag i u) 0 t
  J i := delta (x.J i) (-(x.F+d.S*x.H)*diag i u) 0 t
  R i := delta (x.R i) (gap d x*diag i u-d.L*x.C i u)
    (-(q:ℝ)⁻¹*d.L*x.R i) t
  U i := delta (x.U i) (slope d x*diag i u-d.L₁*x.C i u-d.L*x.D i u)
    (-(q:ℝ)⁻¹*(d.L*x.U i+d.L₁*x.R i)) t
  C i j := delta (x.C i j) (edge x.R u i j) ((q:ℝ)⁻¹*gap d x*diag i j) t
  D i j := delta (x.D i j) (edge x.U u i j) ((q:ℝ)⁻¹*slope d x*diag i j) t
  cSymm i j := by rw [x.cSymm i j,edge_symm _ _ i j,diag_symm i j]
  dSymm i j := by rw [x.dSymm i j,edge_symm _ _ i j,diag_symm i j]

def system (q : ℕ) (a : ℝ) (d : ℝ → Data) : Motion (State q) (Fin q) where
  path r := step (d r) a
  weight _ := (q:ℝ)⁻¹

#print axioms deg_trD

end Sill
end
end Landau.Sharp
