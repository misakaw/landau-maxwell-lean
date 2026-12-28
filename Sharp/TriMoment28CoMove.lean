module
public import Sharp.TriMoment28Carry
public import Sharp.TriMoment28End
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

namespace Rotation

open scoped Matrix
open Arc (Speed)

variable {x z : ℝ} {Q : ℝ → ℝ} {N : ℕ}

def Moves (x z : ℝ) (V : ℝ → TriGauss.Point) (Y : TriGauss.Point) : Prop :=
  ∀ j, Speed x z (fun r => V r j) (Y j)

def Evolves (x z : ℝ) (P : ℝ → TriGauss.Mat) (A : TriGauss.Mat) : Prop :=
  ∀ i j, Speed x z (fun r => P r i j) (A i j)

variable {V W : ℝ → TriGauss.Point} {X Y : TriGauss.Point}

theorem Moves.unique (hz : z ≠ 0) (hV : Moves x z V X) (hW : Moves x z V Y) :
    X = Y := by
  funext j
  have hh := HasDerivAt.unique (hV j) (hW j)
  exact mul_right_cancel₀ hz ((div_eq_div_iff hz hz).mp hh)

theorem Moves.smul (hV : Moves x z V X) (c : ℝ) :
    Moves x z (fun r => c • V r) (c • X) :=
  fun j => (hV j).scale c

theorem Moves.add (hV : Moves x z V X) (hW : Moves x z W Y) :
    Moves x z (fun r => V r+W r) (X+Y) :=
  fun j => (hV j).add (hW j)

theorem Moves.sub (hV : Moves x z V X) (hW : Moves x z W Y) :
    Moves x z (fun r => V r-W r) (X-Y) :=
  fun j => (hV j).sub (hW j)

theorem Moves.applyMat (hV : Moves x z V X) (B : TriGauss.Mat) :
    Moves x z (fun r => B *ᵥ V r) (B *ᵥ X) := by
  intro j
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  exact (((hV 0).scale _).add ((hV 1).scale _)).add ((hV 2).scale _)

theorem Grid.move (g : Grid x z Q) (hn : 0 < N) (σ : Pattern N) {i : ℕ} (hi : i < 3) :
    Moves x z (fun r => col (Q r) N σ i) (dcol (Q x) N σ i) := by
  have hz (j : Coord) (hj : 3 ≤ j.val) : initial i j = 0 :=
    ite_eq_right (show j.val ≠ i by omega)
  have hh := g.columns hn (initial i) (hz 3 (by decide)) (hz 4 (by decide)) (hz 5 (by decide)) N σ
  intro j
  simp only [← column_eval]
  fin_cases j
  · exact hh.a
  · exact hh.b
  · exact hh.c

theorem clock_ne (hq : q ∈ Ico (1/2:ℝ) 1) : -q*(1-q) ≠ 0 := by
  exact mul_ne_zero (neg_ne_zero.mpr (by linarith only [hq.1])) (sub_pos.mpr hq.2).ne'

theorem grid_self (hq : q ∈ Ico (1/2:ℝ) 1) :
    Grid q (-q*(1-q)) (fun t => t) :=
  ⟨hq,Speed.self (clock_ne hq)⟩

theorem transfer_col (hq : q ∈ Ico (1/2:ℝ) 1) (hn : 0 < N)
    {i j : ℕ} (hi : i < 3) (hj : j < 3) (a : ℝ) (P : TriGauss.Mat) (σ τ : Pattern N)
    (he : ∀ u, P *ᵥ col u N σ i = a • col u N τ j) :
    P *ᵥ dcol q N σ i = a • dcol q N τ j := by
  have hu := ((grid_self hq).move hn σ hi).applyMat P
  have hv := ((grid_self hq).move hn τ hj).smul a
  simp only [he] at hu
  exact hu.unique (clock_ne hq) hv

end Rotation

#print axioms Rotation.Grid.move
#print axioms Rotation.transfer_col

end
end Landau.Sharp.TriMoment
