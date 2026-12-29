module
public import Sharp.Rim29Affine
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Rim
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open Branch Stage Roll
open Flex (Mat)
open Trace29 (rotatedDiag rotatedFamily)
open scoped Matrix BigOperators
variable {μ : Measure (Space d)} {T r t h s : ℝ}
  {x z : Space d} {k : Fin d} {i n : ℕ} {A B : Mat d} {g : Grid T}
open Trace29 (pathHeatStep pathDriftStep physicalStepVariance rotatedPerturbation)
open BeamModel (beta)
variable {δ θ : ℝ} {a : Space d}
open Sway (Track)
open scoped MatrixOrder
variable {O : Fin g.size → Mat d}
variable {m : Mesh d T}

/-- The rotations looking forward from each injection, indexed by
the same finite alphabet as the physical score packet. -/
def axes (m : Mesh d T) (k : Fin d) (j : Fin (Fintype.card m.Words)) :=
  Path.O m k (Branch.enumerate m.Words j)

theorem axes_orth (hd : 2 ≤ d) (m : Mesh d T) (k : Fin d) (j : Fin (Fintype.card m.Words))
    (i : Fin m.grid.size) : Orth (axes m k j i) :=
  Path.orth _ _ _ hd i

def track (m : Mesh d T) (k : Fin d) (x : Space d) (δ : ℝ) (a : Space d) :
    Track (Fintype.card m.Words) d where
  w := (m.packet k x).w
  C θ j := C k m.grid δ a (axes m k j) θ
  P _ j := P m.grid a (axes m k j)
  Y _ j := (scale T)⁻¹ • ((m.packet k x).Y j)
  V _ _ := 0
  H j := (m.packet k x).H j / scale T

def amplitude (T : ℝ) (k : Fin d) (x : Space d) :=
  2*T*Hot.transverse k x/scale T^2

theorem track_proper (hd : 2 ≤ d) (ht : 0 < T) (hδ : δ ∈ Icc (0:ℝ) (1/10))
    (ha : ∀ b, |a b| ≤ δ) (hθ : θ ∈ Ioo (-1:ℝ) 2) (m : Mesh d T) (k : Fin d) (x : Space d) :
    Sway.Proper (track m k x δ a).w ((track m k x δ a).C θ) := by
  let _ : Nonempty (Fin d) := ⟨k⟩
  exact ⟨collect_wt (m.finalNode k x),collect_tot (m.finalNode k x),fun j =>
    pos hd ht hδ ha hθ k (axes_orth hd m k j)⟩

theorem smooth (hd : 2 ≤ d) (ht : 0 < T) (hδ : δ ∈ Icc (0:ℝ) (1/10))
    (ha : ∀ b, |a b| ≤ δ) (hk : a k = 0) (hθ : θ ∈ Ioo (-1:ℝ) 2)
    (m : Mesh d T) (x : Space d) : (track m k x δ a).Smooth 0 θ := by
  refine ⟨track_proper hd ht hδ ha hθ m k x,fun j => symmetric _ _ _,?_,?_,
    fun _ _ _ => continuousAt_const,fun _ _ => continuousAt_const⟩
  · intro j i b
    simp only [track,Sway.boostMat,Matrix.of_apply,Pi.zero_apply,zero_mul,add_zero]
    exact derivative m.grid δ (axes m k j) θ hk i b
  intro j i
  simp only [track,Sway.boostVec,Pi.zero_apply,zero_mul,add_zero]
  exact hasDerivAt_const _ _

theorem around (hd : 2 ≤ d) (ht : 0 < T) (hδ : δ ∈ Icc (0:ℝ) (1/10))
    (ha : ∀ b, |a b| ≤ δ) (hk : a k = 0) (hθ : θ ∈ Icc (0:ℝ) 1)
    (m : Mesh d T) (x : Space d) : ∀ᶠ s in 𝓝 θ, (track m k x δ a).Smooth 0 s := by
  have hh : Ioo (-1:ℝ) 2 ∈ 𝓝 θ := Ioo_mem_nhds (by linarith [hθ.1]) (by linarith [hθ.2])
  exact Filter.eventually_of_mem hh fun _ hs => smooth hd ht hδ ha hk hs m x

#print axioms track_proper
#print axioms around

end Rim
end
end Landau.Sharp
