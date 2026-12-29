module
public import Sharp.Sill29Fields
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
variable {d : ℝ → Data} {x : State q} {r : ℝ}
/-- State-valued first and second increments for the formal
path-time model. Both preserve symmetry of the two cold arrays. -/
def gust (d : Data) (a : ℝ) (x : State q) (u : Fin q) : State q where
  F := d.B*x.G u
  H := d.B₁*x.G u+d.B*x.J u
  G i := -(a+d.S*x.F)*diag i u
  J i := -(x.F+d.S*x.H)*diag i u
  R i := gap d x*diag i u-d.L*x.C i u
  U i := slope d x*diag i u-d.L₁*x.C i u-d.L*x.D i u
  C i j := edge x.R u i j
  D i j := edge x.U u i j
  cSymm := edge_symm _ _
  dSymm := edge_symm _ _

def wind (d : Data) (x : State q) : State q where
  F := 0
  H := 0
  G := 0
  J := 0
  R i := -(q:ℝ)⁻¹*d.L*x.R i
  U i := -(q:ℝ)⁻¹*(d.L*x.U i+d.L₁*x.R i)
  C i j := (q:ℝ)⁻¹*gap d x*diag i j
  D i j := (q:ℝ)⁻¹*slope d x*diag i j
  cSymm i j := by rw [diag_symm i j]
  dSymm i j := by rw [diag_symm i j]

theorem gust_view (d : Data) (a : ℝ) (x : State q) (u : Fin q) (i : Coord q) :
    view i (gust d a x u) = drive d a x u i := by cases i <;> rfl

theorem wind_view (d : Data) (x : State q) (i : Coord q) :
    view i (wind d x) = drift d x i := by cases i <;> rfl

theorem tr_edge (g : Fin q → ℝ) (u : Fin q) :
    tr (edge g u) = 2*g u := by
  simp [tr,edge,diag,Finset.sum_add_distrib,two_mul]

theorem tr_diag (g : ℝ) :
    tr (q:=q) (fun i j => g*diag i j) = (q:ℝ)*g := by
  simp [tr,diag]

theorem tr_unit [NeZero q] (g : ℝ) :
    tr (q:=q) (fun i j => (q:ℝ)⁻¹*g*diag i j) = g := by
  rw [tr_diag,← mul_assoc,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne q)),one_mul]

theorem tr_step (d : Data) (a : ℝ) (x : State q) (u : Fin q) (t : ℝ) :
    tr (step d a x u t).C =
      delta (tr x.C) (tr (gust d a x u).C) (tr (wind d x).C) t ∧
    tr (step d a x u t).D =
      delta (tr x.D) (tr (gust d a x u).D) (tr (wind d x).D) t := by
  simp only [tr,step,gust,wind,delta,Finset.sum_add_distrib,Finset.mul_sum,and_self]

#print axioms tr_step

end Sill
end
end Landau.Sharp
