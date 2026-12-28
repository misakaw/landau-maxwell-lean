module
public import Sharp.AlignLaw28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Align

open Landau.Dynamics Landau.Velocity.Atom

variable {P : Space d ≃L[ℝ] Space d} {j : Fin d} {x y w : Space d} {c z u v : ℝ}

theorem spin_total (x : Space d) :
    (∑ i, ∑ k, r2 (spinVec i k x)) = 2*order d*r2 x := by
  calc
    _ = ∑ j, ∑ i, ∑ k, spinVec i k x j * spinVec i k x j := by
      rw [Finset.sum_comm (f := fun j i => ∑ k, spinVec i k x j * spinVec i k x j)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm (f := fun j k => spinVec i k x j * spinVec i k x j)]
      simp only [r2,sq]
    _ = _ := by
      simp only [spin_product,ite_true,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      simp only [r2,sq,order]
      ring

def gap (P : Space d ≃L[ℝ] Space d) (M : ℝ → Fin d → ℝ) (t : ℝ) (x y : Space d)
    (a : Channel d) := P (maxwellNoise M a t x) - noise P M a t y

theorem gap_add {M : ℝ → Fin d → ℝ} (hm : Allowed (M t))
    (x y : Space d) (P : Space d ≃L[ℝ] Space d) (i : Fin d) :
    r2 (gap P M t x y (.inl i)) = 2*count d*M t i*r2 (P (e i)-e i) := by
  have hc := count_nonneg d
  rw [gap,noise,maxwellNoise,maxwellNoise,map_smul,← smul_sub,r2_smul,mul_pow,
    Real.sq_sqrt (by positivity),Real.sq_sqrt (hm.nonneg _)]

theorem gap_turn (hd : 2 ≤ d) (hp : Orthogonal P) (M : ℝ → Fin d → ℝ)
    (t : ℝ) (x y : Space d) (i k : Fin d) :
    r2 (gap P M t x y (.inr (i,k))) =
      count d/order d * r2 (spinVec i k (x-P.symm y)) := by
  have hc := count_nonneg d
  have ho := order_pos hd
  rw [gap,noise,← map_sub,hp.norm,maxwellNoise,maxwellNoise,← smul_sub,r2_smul,
    Real.sq_sqrt (by positivity)]
  rw [show spinVec i k x - spinVec i k (P.symm y) = spinVec i k (x-P.symm y) by
    simp only [spinVec,Pi.sub_apply,sub_smul]; abel]

theorem gap_total (hd : 2 ≤ d) (hp : Orthogonal P)
    {M : ℝ → Fin d → ℝ} (hm : Allowed (M t)) (x y : Space d) :
    uniform (fun a => r2 (gap P M t x y a)) =
      2 * (∑ i, M t i * r2 (P (e i)-e i)) + 2 * r2 (P x-y) := by
  have : NeZero d := ⟨by omega⟩
  have hn := (count_pos d).ne'
  have ho := (order_pos hd).ne'
  have he : r2 (x-P.symm y) = r2 (P x-y) := by
    rw [← hp.norm (x-P.symm y),map_sub,P.apply_symm_apply]
  change (count d)⁻¹ * (∑ a, r2 (gap P M t x y a)) = _
  rw [channels]
  simp only [gap_add hm,gap_turn hd hp,mul_assoc (2*count d),← Finset.mul_sum,spin_total,he]
  field_simp

#print axioms gap_total

end Align

end
end Landau.Sharp
