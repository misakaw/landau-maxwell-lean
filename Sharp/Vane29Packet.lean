module
public import Sharp.Vane29Leak
public import Sharp.Vane29Moment
public import Sharp.Vane29Sequence
public import Sharp.Keel29Corners
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Vane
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

def packet (m : Mesh d T) (k : Fin d) (x : Space d) (δ ξ : ℝ) : Packet d where
  size := Fintype.card m.Words
  w := (Arch.track m k x δ 0).w
  Q := (Arch.track m k x δ 0).C ξ
  Y := (Arch.track m k x δ 0).Y ξ
  H := (Arch.track m k x δ 0).H

theorem cost_eq (m : Mesh d T) (k : Fin d) (x : Space d) (δ ξ : ℝ) (M : Space d) :
    (packet m k x δ ξ).cost k = (Arch.track m k x δ M).value k ξ := rfl

theorem packet_control (hu : Strip d T δ v)
    (hg : Flux.increasing m.grid) (hξ : ξ ∈ Ioc (0:ℝ) (scale T))
    (hn : 1 ≤ B) (hb : (∫ z, (z k)^2 ∂(packet m k x δ ξ).prob) ≤ B) :
    Control (packet m k x δ ξ) k 1 (Rim.amplitude T k x) B := by
  have hh : scale T < 1/10 := by linarith only [hu.hi,hu.pos]
  have hx : ξ ∈ Ioo (0:ℝ) 1 := ⟨hξ.1,by linarith only [hξ.2,hh]⟩
  have hδ := Ioc_subset_Icc_self hu.range
  have ha := Arch.bounded hu.dim hu.time hg hδ ⟨hξ.1,hξ.2.trans_lt hh⟩ k x 0
  refine control (P:=packet m k x δ ξ) ha.smooth.self_of_nhds.proper ha.precision
    ?_ ha.second hn hb
  exact fun i b hn => off_precision hu.dim hu.time hδ hx (hξ.2.trans hu.short)
    m k (Branch.enumerate m.Words i) hn

def sequence (k : Fin d) (x : Space d) (δ : ℝ) (G : ℕ → Grid T) (a : ℕ → ℝ) :=
  fun i => packet (Keel.skeleton d (G i)) k x δ (a i)

theorem caps (hu : Strip d T δ v)
    (hg : Arch.Small T G) (ha : ∀ i, a i ∈ Ioc 0 (scale T))
    (ho : Chime.Converges (fun i => (sequence k x δ G a i).prob) μ) :
    Caps (sequence k x δ G a) k 1 (Rim.amplitude T k x) := by
  let c := ∫ z, (z k)^2 ∂μ
  let D := 1+|c|
  have hl : c < D := lt_of_le_of_lt (le_abs_self c) (lt_add_of_pos_left _ zero_lt_one)
  refine ⟨D,?_⟩
  filter_upwards [(ho ((Poly.variable k).pow 2)).eventually (gt_mem_nhds hl)] with i hi
  exact packet_control (m:=Keel.skeleton d (G i)) hu (hg.1 i) (ha i)
    (le_add_of_nonneg_right (abs_nonneg _)) hi.le

#print axioms cost_eq
#print axioms caps

end Vane
end
end Landau.Sharp
