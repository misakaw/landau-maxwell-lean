module
public import Sharp.Beryl29Bill
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Beryl
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Vista (clock damp cap normFactor chartUnit price Strip)
variable {T t r s u v ξ δ : ℝ} {i : ℕ} {g : Grid T}
open Flex (Mat)
open Sway (Track changeCov changeVec)
open scoped Matrix MatrixOrder
variable {x z L : Space d} {k : Fin d} {Q : Mat d}
open Branch (Mesh)
open Rim (Orth orbit later)
open Trace29 (pathHeatStep pathDriftStep rotatedFamily physicalStepVariance)
variable {m : Mesh d T} {w : m.Words}
open Arch (amount time start output point spread subtract scaleAt)
variable {ι : Type*} [Fintype ι] {J : Cloud ι d} {M : Space d} {ε η : ℝ}
open scoped BigOperators
open Arch (raw units raw_upper raw_floor)
open Keel (low high)
variable {b : Fin d} {W B : ℝ}
open Glide (Packet)
variable {μ : Measure (Space d)} {G : ℕ → Grid T} {a : ℕ → ℝ}
open Vista (travelTime loadAt spreadAt coldAt)
open Vane (packet sequence)
variable {A D r H : ℝ}
open Roll (Draw turn cold coldAngle)
/-- Only the original cold turns are used, in their original order. -/
def coldTurn (k : Fin d) (h : ℝ) (p : Draw d) :=
  turn (cold k p.1.1 p.1.2) (coldAngle d h)

def coldPath (k : Fin d) (g : Grid T) (w : Branch.Word g.size (Draw d)) (i : ℕ) :=
  if hi : i < g.size then coldTurn k (g.dt i) (w ⟨i,hi⟩) else 1

def orientation (k : Fin d) (g : Grid T) (w : Branch.Word g.size (Draw d)) :=
  orbit (coldPath k g w) g.size

theorem coldPath_orth (k : Fin d) (g : Grid T) (w : Branch.Word g.size (Draw d)) (i : ℕ) :
    Orth (coldPath k g w i) := by
  unfold coldPath
  split
  · exact (Roll.cold_simple _ _ _).orthogonal' _
  simp [Orth]

theorem orientation_orth (k : Fin d) (g : Grid T) (w : Branch.Word g.size (Draw d)) :
    Orth (orientation k g w) :=
  Rim.orbit_orth _ (coldPath_orth k g w) _

def undo (k : Fin d) (x : Space d) (δ : ℝ) (G : ℕ → Grid T) (a : ℕ → ℝ)
    (i : ℕ) (j : Fin (sequence k x δ G a i).size) : Mat d :=
  (orientation k (G i) (Branch.enumerate (Keel.skeleton d (G i)).Words j))ᵀ

theorem undo_orth (k : Fin d) (x : Space d) (δ : ℝ) (G : ℕ → Grid T) (a : ℕ → ℝ)
    (i : ℕ) (j : Fin (sequence k x δ G a i).size) :
    Orth (undo k x δ G a i j) :=
  (orientation_orth _ _ _).rev

theorem basic (hu : Strip d T δ v) (hg : Arch.Small T G) (ha : ∀ n, a n ∈ Ioc 0 (scale T))
    (k : Fin d) (x : Space d) (i : ℕ) :
    let R := sequence k x δ G a i
    Sway.Proper R.w R.Q ∧ Chime.Moments R.prob := by
  let R := sequence k x δ G a i
  let C := ∫ z, (z k)^2 ∂R.prob
  have hh : Vane.Control R k 1 (Rim.amplitude T k x) (1+|C|) :=
    Vane.packet_control (m:=Keel.skeleton d (G i)) hu (hg.1 i) (ha i)
      (le_add_of_nonneg_right (abs_nonneg _))
      ((le_abs_self C).trans (le_add_of_nonneg_left zero_le_one))
  obtain ⟨_,hb⟩ := hh.some_bound
  exact ⟨hh.proper,Chime.moments hb⟩

#print axioms undo_orth
#print axioms basic

end Beryl
end
end Landau.Sharp
