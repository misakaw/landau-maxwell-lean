module
public import Sharp.Line28Force
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Line
open Delta Two
variable {k i j : Fin d} {x c v A Y Z B T : ℝ}

variable {R : Clock} {G : Gauge} {p : Space d} {P Q U V : ℝ → ℝ}

def packet (k : Fin d) (P Q : ℝ → ℝ) (s : ℝ) := axis k (P s) (Q s)

structure Barrier (d : ℕ) (R : Clock) (G : Gauge) (T : ℝ)
    (P Q U V : ℝ → ℝ) : Prop where
  start : 0 ≤ P 0 ∧ 0 ≤ Q 0
  cont : ContinuousOn P (Icc 0 T) ∧ ContinuousOn Q (Icc 0 T)
  rate : ∀ s ∈ Ioc 0 T, HasDerivAt P (U s) s ∧ HasDerivAt Q (V s) s
  upper : ∀ s ∈ Ioc 0 T,
    -4*P s+2*Q s+hot d s (R.u s) (R.c s) (G.H s) (G.D s) ≤ U s ∧
    -2*Axial.n (order d)*Q s+2*P s/order d+
      cold d s (R.u s) (R.c s) (G.H s) (G.D s) ≤ V s

theorem Barrier.compare (hb : Barrier d R G T P Q U V) (hd : 2 ≤ d)
    (hs : Standard μ) (hk : AxialData μ k) (hp : ∀ i, 0 < p i)
    (hG : G.κ = 0) (hi : Initial R G μ k) :
    Comparison R G μ k p T (packet k P Q) (packet k U V) 0 := by
  refine ⟨hi,?_,?_,?_,?_⟩
  · intro i
    unfold packet axis
    split
    · exact hb.start.1
    exact hb.start.2
  · intro i
    by_cases he : i = k
    · simpa only [packet,axis,ite_eq_left he] using hb.cont.1
    simpa only [packet,axis,ite_eq_right he] using hb.cont.2
  · intro s ht i
    by_cases he : i = k
    · simpa only [packet,axis,ite_eq_left he] using (hb.rate s ht).1
    simpa only [packet,axis,ite_eq_right he] using (hb.rate s ht).2
  intro s ht
  rw [zero_rent hs hk,add_zero,penalty,hG,forcing_line hd hs hk ht.1]
  apply Finset.sum_nonpos
  intro i _
  apply mul_nonpos_of_nonneg_of_nonpos (evolve_pos hd hp ht.2 i).le
  rw [packet,axis_loss hd,packet,sub_nonpos]
  unfold axis
  split
  · exact (hb.upper s ht).1
  exact (hb.upper s ht).2

theorem start (hd : 2 ≤ d) (hs : Standard μ) (hk : AxialData μ k) (hG : G.κ = 0)
    (ha : Tendsto (fun s => top d s (R.u s) (G.H s)) (𝓝[>] (0:ℝ)) (𝓝 A))
    (hy : Tendsto (fun s => low d s (R.u s) (G.H s)) (𝓝[>] (0:ℝ)) (𝓝 Y)) :
    Initial R G μ k := by
  intro i
  by_cases hi : i = k
  · refine ⟨A,ha.congr' ?_⟩
    filter_upwards with s
    simp only [hG,project hd hs hk,axis,ite_eq_left hi]
  refine ⟨Y,hy.congr' ?_⟩
  filter_upwards with s
  simp only [hG,project hd hs hk,axis,ite_eq_right hi]

#print axioms Barrier.compare
#print axioms start

end Line

end Dual

end
end Landau.Sharp
