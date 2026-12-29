module
public import Sharp.Arch29Upper
public import Sharp.Rim29Actual
public import Sharp.Trace29PhysicalMixture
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
open Arch (raw units raw_upper raw_floor)
variable {b : Fin d} {l p : ℝ}

theorem tr (hd : 4 ≤ d) (hT : 0 < T) (hξ : ξ ∈ Ioo (0:ℝ) 1)
    (m : Mesh d T) (k : Fin d) (w : m.Words) (δ : ℝ) :
    (raw m k w δ ξ).trace = (d:ℝ)*ξ := by
  let f := Arch.warped hd hT hξ m.grid
  have hd' : 2 ≤ d := by omega
  exact Trace29.physical_mixture_trace (ι:=Fin f.size) (Arch.tail m k w ξ) (Arch.heat m k δ ξ)
    (Rim.weight f) ξ (fun i => (Arch.tail_orth m k w hd' ξ i).reverse)
    (fun i => Trace29.physical_step_trace k (Rim.weight f i) (Rim.drift d f i)
      (amount T δ ξ) (beta d) 0 0 (Rim.beta_id hd') rfl (by simp))
    ((Rim.weight_total f).trans (Arch.scale_time hξ.2))

theorem widths_sum (hd : 2 ≤ d) (δ t : ℝ) :
    bandClock d δ t + ((d:ℝ)-1) * Vista.cap d δ t = (d:ℝ)*scale t := by
  have he : bandClock d δ t = scale t-(1-δ)*Chord.driftWidth d t := by
    simp only [bandClock,Chord.driftWidth,scale,fisherClock]
    ring
  have hh : beta d*((d:ℝ)-1)*((1-δ)*Chord.driftWidth d t) =
      (1-δ)*Chord.driftWidth d t := by rw [Rim.beta_id hd,one_mul]
  rw [he,Vista.cap]
  linarith only [hh]

theorem diag_le (hQ : Q ≤ p • (1 : Mat d)) (b : Fin d) : Q b b ≤ p := by
  have h : 0 ≤ (p • (1 : Mat d)-Q) b b := (Matrix.le_iff.mp hQ).diag_nonneg
  simpa [Matrix.sub_apply,Matrix.smul_apply,sub_nonneg] using h

theorem leak (hQ : Q ≤ p • (1 : Mat d))
    (htr : Q.trace = l+((d:ℝ)-1)*p) (hb : b ≠ k) :
    l+p-Q b b ≤ Q k k := by
  let v (a : Fin d) := p-Q a a
  have hv (a) : 0 ≤ v a := sub_nonneg.mpr (diag_le hQ a)
  have he : ∑ a, v a = p-l := by
    unfold v
    rw [Finset.sum_sub_distrib,show (∑ a, Q a a) = Q.trace from rfl,htr]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have hh : ∑ a ∈ ({b,k} : Finset (Fin d)), v a ≤ ∑ a, v a :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ => hv a
  rw [he,Finset.sum_pair hb] at hh
  dsimp [v] at hh
  linarith only [hh]

#print axioms tr
#print axioms leak

end Vane
end
end Landau.Sharp
