module
public import Sharp.Arc28Variation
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


open AngleMix

variable {n : ℕ} {w : Fin n → ℝ} {P : Fin n → Sym} {C : ℝ}

theorem Proper.smooth (h : Proper w P) (Y : Fin n → Point2) :
    ContDiff ℝ ∞ (ensemble w P Y) := by
  rw [h.affine]
  exact finiteAffineGaussianDensity_smooth _ _ _

theorem Proper.gradient (h : Proper w P) (Y : Fin n → Point2) (j : Fin 2) :
    D j (ensemble w P Y) =
      fun X => ∑ i, w i * D j ((P i).normal (Y i)) X := by
  funext X
  have hs (i : Fin n) : ContDiff ℝ ∞ (fun Z => w i*(P i).normal (Y i) Z) :=
    contDiff_const.mul ((h.pos i).smooth _)
  unfold ensemble
  rw [D_sum j X Finset.univ (fun i Z => w i*(P i).normal (Y i) Z) (fun i _ => hs i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [D_mul j X contDiff_const ((h.pos i).smooth _),D_const,zero_mul,zero_add]

theorem Proper.bv (h : Proper w P) (Y : Fin n → Point2)
    (hb : ∀ i, BVBound ((P i).normal (Y i)) C) :
    BVBound (ensemble w P Y) C := by
  have hi (j : Fin 2) : Integrable (D j (ensemble w P Y)) := by
    rw [h.gradient]
    exact integrable_finsetSum _ (fun i _ => ((hb i).der j).const_mul (w i))
  refine ⟨⟨h.integrable Y,fun X => (h.lower Y X).le⟩,h.smooth Y,(h.integral _).le,hi,?_⟩
  intro j
  have ht (i : Fin n) := ((hb i).der j).abs.const_mul (w i)
  apply le_trans (b:=∫ X, ∑ i, w i*|D j ((P i).normal (Y i)) X|)
  · apply integral_mono (hi j).abs (integrable_finsetSum _ (fun i _ => ht i))
    intro X
    rw [h.gradient]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl
      (fun i _ => by rw [abs_mul,abs_of_nonneg (h.nonneg i)]))
  rw [integral_finsetSum _ (fun i _ => ht i)]
  simp only [integral_const_mul]
  exact (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ((hb i).bound j)
    (h.nonneg i))).trans_eq (by rw [← Finset.sum_mul,h.mass,one_mul])

def variationCap (x y : ℝ) := 1+2*x/lowerDet (rootQ x) y

theorem physical_bv (hx : x ∈ Ioc (0:ℝ) (3/25)) (hy : y ∈ Icc (0:ℝ) (3/5))
    {N : ℕ} (hn : 0 < N) (Y : Point2) :
    BVBound (physicalDensity N y x Y) (variationCap x y) := by
  have hp := physical_proper hx hy hn
  have h := root_range hx hy
  apply hp.bv
  intro i
  have hd : lowerDet (rootQ x) y ≤ (physicalP N y x i).det := by
    rw [physicalP,spread_eq hx.2]
    exact (sample_bounded h hn i).determinant _
  have ha := hp.pos i
  have hc : 0 < (physicalP N y x i).c :=
    pos_of_mul_pos_right (show 0 < (physicalP N y x i).a*(physicalP N y x i).c by
      have hk := ha.2
      unfold Sym.det at hk
      linarith only [hk,sq_nonneg (physicalP N y x i).b]) ha.1.le
  have ht : (physicalP N y x i).a+(physicalP N y x i).c = 2*x := by
    simp only [physicalP,spread,mat]
    ring
  have hh : 1/(physicalP N y x i).det*(2*x) ≤ 2*x/lowerDet (rootQ x) y := by
    rw [div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_left (by have := hx.1; positivity) h.det_pos hd
  exact ha.variation_bound _
    ((mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left ha.1.le).trans_eq ht)
      (one_div_pos.mpr ha.2).le).trans hh)
    ((mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right hc.le).trans_eq ht)
      (one_div_pos.mpr ha.2).le).trans hh)

#print axioms physical_bv

end Arc

end
end Landau.Sharp
