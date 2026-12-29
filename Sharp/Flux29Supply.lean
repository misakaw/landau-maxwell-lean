module
public import Sharp.Flux29Scalar
public import Sharp.Branch29Mesh
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Flux
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Readout Grid)
open Stage Roll
open Chord (driftWidth)
variable {μ : Measure (Space d)} {T r t h s m : ℝ}
  {x z : Space d} {k : Fin d} {i n : ℕ} {f : Space d → ℝ}

def diagonal (μ : Measure (Space d)) (s h : ℝ) : Space d :=
  fun b => part d h (prescribed μ s b)

theorem diag_range (hd : 2 ≤ d) (hμ : Standard μ) (hs : 0 ≤ s) (b : Fin d) :
    prescribed μ s b ∈ Icc (0:ℝ) d := by
  have ha := hμ.prescribed_allowed hd hs
  exact ⟨ha.1 _,(Finset.single_le_sum (f:=prescribed μ s)
    (fun i _ => ha.1 i) (Finset.mem_univ b)).trans_eq ha.2⟩

theorem total (hd : 2 ≤ d) (hμ : Standard μ) (hs : 0 ≤ s) (hh : 0 < h) :
    h*(∑ i, 2*diagonal μ s h i) = (d:ℝ)*scale h := by
  have he (b : Fin d) : h*(2*diagonal μ s h b) =
      scale h + (prescribed μ s b-1)*driftWidth d h := by
    rw [diagonal,← mul_assoc,mul_comm h,part_eq d hh]
  rw [Finset.mul_sum]
  simp only [he,Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_sub_distrib,
    (hμ.prescribed_allowed hd hs).2,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,sub_self,zero_mul,add_zero]

theorem supply (hd : 2 ≤ d) (hμ : Standard μ) (hs : 0 ≤ s) (hh : 0 < h) (hr : (d:ℝ) ≤ r) :
    Supply (diagonal μ s h) h r := by
  refine ⟨hh,fun i => part_pos hd hh (diag_range hd hμ hs i).1,fun i => ?_,?_⟩
  · exact (part_upper hd hh (diag_range hd hμ hs i).2).trans (add_le_add hr le_rfl)
  rw [total hd hμ hs hh]
  have he := mul_le_mul_of_nonneg_right hr (scale_range hh).1.le
  unfold scale at he ⊢
  linarith only [he]

theorem near (hd : 2 ≤ d) (hμ : Standard μ) (hs : 0 ≤ s) (hh : 0 < h) (hh' : h ≤ 1)
    (hr : 6*(d:ℝ)+4 ≤ r) :
    Near (diagonal μ s h) (prescribed μ s) (radius r h) (r+1) := by
  have h0 : 1 ≤ r := by linarith only [hr,Nat.cast_nonneg (α:=ℝ) d]
  have hl : h ≤ radius r h := by
    have ht : h ≤ Real.sqrt h :=
      (Real.le_sqrt hh.le hh.le).mpr (by rw [sq]; exact mul_le_of_le_one_right hh.le hh')
    exact ht.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) h0)
  have hn := zero_le_one.trans h0
  apply near_of_le (add_nonneg hn zero_le_one) (hh.trans_le hl)
  exact fun i => (part_error hd hh (diag_range hd hμ hs i)).trans
    (mul_le_mul (hr.trans (le_add_of_nonneg_right zero_le_one)) hl hh.le
      (add_nonneg hn zero_le_one))

def mesh (μ : Measure (Space d)) (g : Grid T) : Branch.Mesh d T :=
  ⟨g,fun i => diagonal μ (g.time i) (g.dt i)⟩

theorem suitable (hd : 2 ≤ d) (hμ : Standard μ) (hr : 6*(d:ℝ)+4 ≤ r)
    {g : Grid T} (hg : ∀ i, i < g.size → g.dt i ∈ Ioc (0:ℝ) 1) :
    (mesh μ g).Suitable r (prescribed μ) := by
  have hr' : (d:ℝ) ≤ r := by linarith only [hr,Nat.cast_nonneg (α:=ℝ) d]
  exact ⟨fun i hi => supply hd hμ (g.mem (i:=i) hi.le).1 (hg i hi).1 hr',
    fun i hi => near hd hμ (g.mem (i:=i) hi.le).1 (hg i hi).1 (hg i hi).2 hr⟩

#print axioms total
#print axioms supply
#print axioms suitable

end Flux
end
end Landau.Sharp
