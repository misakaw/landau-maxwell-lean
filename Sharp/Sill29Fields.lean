module
public import Sharp.Sill29State
public import Sharp.LatticeFlow29Law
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
def drive (d : Data) (a : ℝ) (x : State q) (u : Fin q) : Coord q → ℝ
  | .F => d.B*x.G u
  | .H => d.B₁*x.G u+d.B*x.J u
  | .G i => -(a+d.S*x.F)*diag i u
  | .J i => -(x.F+d.S*x.H)*diag i u
  | .R i => gap d x*diag i u-d.L*x.C i u
  | .U i => slope d x*diag i u-d.L₁*x.C i u-d.L*x.D i u
  | .C i j => edge x.R u i j
  | .D i j => edge x.U u i j

def drift (d : Data) (x : State q) : Coord q → ℝ
  | .R i => -(q:ℝ)⁻¹*d.L*x.R i
  | .U i => -(q:ℝ)⁻¹*(d.L*x.U i+d.L₁*x.R i)
  | .C i j => (q:ℝ)⁻¹*gap d x*diag i j
  | .D i j => (q:ℝ)⁻¹*slope d x*diag i j
  | _ => 0

theorem step_coord (d : Data) (a : ℝ) (x : State q) (u : Fin q) (t : ℝ) (i : Coord q) :
    view i (step d a x u t) = delta (view i x) (drive d a x u i) (drift d x i) t := by
  cases i <;> rfl

theorem coeff (i : Coord q) :
    Coeff (system q a d) r x (view i) (fun u => drive (d r) a x u i)
      (fun _ => drift (d r) x i) := by
  intro u
  change Expansion (fun t => view i (step (d r) a x u t)) _ _ _
  simp_rw [step_coord]
  exact Expansion.plain _ _ _

structure Smooth (d : ℝ → Data) : Prop where
  S : ContinuousOn (fun r => (d r).S) (Icc 0 1)
  B : ContinuousOn (fun r => (d r).B) (Icc 0 1)
  B₁ : ContinuousOn (fun r => (d r).B₁) (Icc 0 1)
  L : ContinuousOn (fun r => (d r).L) (Icc 0 1)
  L₁ : ContinuousOn (fun r => (d r).L₁) (Icc 0 1)
  H : ContinuousOn (fun r => (d r).H) (Icc 0 1)
  H₁ : ContinuousOn (fun r => (d r).H₁) (Icc 0 1)

theorem Smooth.regular (h : Smooth d) (a : ℝ) (i : Coord q) :
    Regular (system q a d) (view i) := by
  intro x
  refine ⟨fun r u => drive (d r) a x u i,fun r _ => drift (d r) x i,?_,?_,
    fun _ _ => coeff i⟩
  all_goals
    intro u
    obtain ⟨hS,hB,hB₁,hL,hL₁,hH,hH₁⟩ := h
    cases i <;> dsimp [drive,drift,gap,slope] <;> fun_prop

theorem Smooth.law (h : Smooth d) (a : ℝ) (x : State q) :
    ∃ (ι : Type) (_ : Fintype ι) (points : ι → State q) (weights : ℝ → ι → ℝ),
      LatticeFlow.Law (poly view 4) (system q a d) x points weights :=
  LatticeFlow.law (LatticeFlow.regular_poly (h.regular a) 4) x

#print axioms Smooth.law

end Sill
end
end Landau.Sharp
