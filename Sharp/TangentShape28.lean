module
public import Sharp.MovingZoom28
public import Sharp.BrownianGain
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Tangent

open ProbabilityTheory Landau.Velocity.Atom
open scoped NNReal

variable {q : ℕ} {j : Fin (q+1)} {v x : Space (q+1)} {c θ : ℝ}


/-- The transverse coordinates, with the order inherited from the ambient space. -/
def side (j : Fin (q+1)) (x : Space (q+1)) : Space q := fun i => x (j.succAbove i)

def base (q : ℕ) : ℝ := ((q:ℝ)+1)/q

def width (q : ℕ) (a : ℝ) := base q + a^2/q

def height (q : ℕ) := Real.sqrt (2*base q/q)

def offset (j : Fin (q+1)) (v : Space (q+1)) : Space q :=
  fun i => side j v i / Real.sqrt (width q (v j))

def floorVar (q : ℕ) (c : ℝ) : ℝ≥0 := (2*q+q*c/base q).toNNReal

def correction (j : Fin (q+1)) (v : Space (q+1)) (t : ℝ) (y : Space q) :=
  v j*t + v j/(q*width q (v j)) * ∑ i, (side j v i * y i + y i^2/2)

def normalize (j : Fin (q+1)) (v : Space (q+1)) (t : ℝ) (x : Space (q+1)) :
    Space q × ℝ :=
  (fun i => side j x i / Real.sqrt (width q (v j)),
   (x j + correction j v t (side j x)) / height q)

@[fun_prop] theorem side_cont (j : Fin (q+1)) : Continuous (side j) := by
  unfold side
  fun_prop

@[fun_prop] theorem correction_cont (j : Fin (q+1)) (v : Space (q+1)) (t : ℝ) :
    Continuous (correction j v t) := by
  unfold correction
  fun_prop

@[fun_prop] theorem normalize_cont (j : Fin (q+1)) (v : Space (q+1)) (t : ℝ) :
    Continuous (normalize j v t) := by
  unfold normalize
  fun_prop

theorem base_pos (hq : 0 < q) : 0 < base q := by unfold base; positivity

theorem width_pos (hq : 0 < q) (a : ℝ) : 0 < width q a := by
  have := base_pos hq
  unfold width
  positivity

theorem height_pos (hq : 0 < q) : 0 < height q := by
  have := base_pos hq
  unfold height
  positivity

theorem floorVar_val (hq : 0 < q) (hc : 0 ≤ c) :
    (floorVar q c : ℝ) = 2*q+q*c/base q := by
  have := base_pos hq
  exact Real.coe_toNNReal _ (by positivity)

theorem floorVar_pos (hq : 0 < q) (hc : 0 ≤ c) : 0 < floorVar q c := by
  have := base_pos hq
  change 0 < (floorVar q c : ℝ)
  rw [floorVar_val hq hc]
  positivity

theorem floorVar_mono (hq : 0 < q) (hc : 0 ≤ c) (hθ : θ ∈ Ioo (0:ℝ) 1) :
    floorVar q c ≤ floorVar q (c/θ) := by
  have := base_pos hq
  have h : c ≤ c/θ := le_div_self hc hθ.1 hθ.2.le
  exact Real.toNNReal_mono (by gcongr)

theorem zoom_axial (j : Fin (q+1)) (θ : ℝ) (v : Space (q+1)) :
    Moving.zoom j θ v j = v j := by simp [Moving.zoom]

theorem zoom_offset (j : Fin (q+1)) (θ : ℝ) (v : Space (q+1)) (i : Fin q) :
    offset j (Moving.zoom j θ v) i = offset j v i / Real.sqrt θ := by
  simp only [offset,side,Moving.zoom,ite_eq_right (Fin.succAbove_ne j i),ite_true]
  ring

theorem zoom_radius (j : Fin (q+1)) (hθ : θ ∈ Ioo (0:ℝ) 1) (v : Space (q+1)) :
    r2 (offset j v) ≤ r2 (offset j (Moving.zoom j θ v)) := by
  apply Finset.sum_le_sum
  intro i _
  rw [zoom_offset,div_pow,Real.sq_sqrt hθ.1.le]
  exact le_div_self (sq_nonneg _) hθ.1 hθ.2.le

end Tangent

end
end Landau.Sharp
