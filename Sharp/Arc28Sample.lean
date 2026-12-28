module
public import Sharp.Arc28Extract
public import Sharp.Arc28Tree
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


open TiltMixed PlaneHeat

def rootQ (x : ℝ) := Real.sqrt (1-x)

theorem rootQ_sq (hx : x ≤ 3/25) : rootQ x ^2 = 1-x :=
  Real.sq_sqrt (by linarith)

theorem loss_root (hx : x ≤ 3/25) : loss (rootQ x) = x := by
  rw [loss,rootQ_sq hx]
  ring

theorem root_range (hx : x ∈ Ioc (0:ℝ) (3/25)) (hy : y ∈ Icc (0:ℝ) (3/5)) :
    Range (rootQ x) y := by
  have hn : 0 ≤ rootQ x := Real.sqrt_nonneg _
  exact ⟨hn,by nlinarith only [rootQ_sq hx.2,hx.1],(loss_root hx.2).trans_le hx.2,hy⟩

theorem Range.clock_domain (h : Range q y) : q ∈ Icc (1/2:ℝ) 1 :=
  ⟨by linarith only [h.floor],h.lt.le⟩

def count (N : ℕ) := Fintype.card (BoolPattern N)

def signsAt (N : ℕ) : Fin (count N) ≃ BoolPattern N := (Fintype.equivFin _).symm

def weight (N : ℕ) (_ : Fin (count N)) := (count N : ℝ)⁻¹

theorem count_pos (N : ℕ) : 0 < count N := Fintype.card_pos

theorem weight_pos (N : ℕ) (i : Fin (count N)) : 0 < weight N i := by
  have hn := count_pos N
  unfold weight
  positivity

theorem weight_sum (N : ℕ) : ∑ i, weight N i = 1 := by
  have hn : (count N : ℝ) ≠ 0 := by exact_mod_cast (count_pos N).ne'
  simp [weight,hn]

def sample (N : ℕ) (x : ℝ) (i : Fin (count N)) := terminal (rootQ x) N (signsAt N i)
def readings (N : ℕ) (y x : ℝ) (i : Fin (count N)) := data (rootQ x) y (sample N x i)
def varianceH (N : ℕ) (y x : ℝ) (i : Fin (count N)) := leftVar (rootQ x) y (sample N x i)
def scoreCap (N : ℕ) (y x : ℝ) (i : Fin (count N)) := timeBound (rootQ x) y (sample N x i)

def endMeans (N : ℕ) (y x : ℝ) :=
  listMean (weight N) (readings N y x) (varianceH N y x) (scoreCap N y x)

theorem endMeans_eq (h : Range (rootQ x) y) (N : ℕ) :
    endMeans N y x = extracts (rootQ x) y (atEnd (rootQ x) N).moments := by
  funext k
  rw [← expected h,atEnd,track_eval]
  let f := fun σ => observation (rootQ x) y (terminal (rootQ x) N σ) k
  change (∑ i, (count N : ℝ)⁻¹ * f (signsAt N i)) = (count N : ℝ)⁻¹ * ∑ σ, f σ
  rw [← Finset.mul_sum,Equiv.sum_comp]

theorem sample_bounded (h : Range (rootQ x) y) {N : ℕ} (hn : 0 < N) (i : Fin (count N)) :
    bounded (rootQ x) (sample N x i) :=
  terminal_bounded h.clock_domain hn _

theorem readings_control (hx : x ∈ Ioc (0:ℝ) (3/25)) (hy : y ∈ Icc (0:ℝ) (3/5))
    {N : ℕ} (hn : 0 < N) (i : Fin (count N)) :
    PathBounds (1-x) x y (varianceH N y x i) (scoreCap N y x i) (readings N y x i) := by
  have h := root_range hx hy
  have hh := path_control (sample_bounded h hn i) h
  rw [loss_root hx.2,rootQ_sq hx.2] at hh
  exact hh

#print axioms endMeans_eq
#print axioms readings_control

end Arc

end
end Landau.Sharp
