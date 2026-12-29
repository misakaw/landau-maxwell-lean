module
public import Sharp.TriGauss28PosteriorMixedMoments
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace TriGauss
open TriBayes TriEntropy AngleMix TriMoment TriMoment.Rotation

theorem hot_bias_score_bound {N : ℕ} {B : Draw N → Mat} {L : ℝ}
    (h : TriEntropy.Proper (chance N) B) (hL : 0 ≤ L)
    (hvar : ∀ i, (B i)⁻¹ 0 0 ≤ 69/100)
    (Y H _V : Draw N → Point3)
    (_hH2 : avg N (fun i => (H i 0)^2) ≤ L)
    (hH4 : avg N (fun i => (H i 0)^4) ≤ 3*L^2) :
    (∫ X : Point3, AngleMix.numerator (chance N) (kernel B Y)
      (fun i X => (dot3 (hotOnly H i)
        (observedNegativeScore3 (chance N) (kernel B Y) (field B Y) X))^2) X) ≤
      207/100*L := by
  have h4 : ∑ i, chance N i*(H i 0)^4 ≤ 3*L^2 := by
    simpa [TriMoment.Rotation.avg] using hH4
  have hn := gaussian_component_square_score_bound_207 B Y
    (fun i => H i 0) (chance N) h.spd h.wt h.tot 0 L hL h4 hvar
  have heq : (fun X : Point3 => AngleMix.numerator (chance N) (kernel B Y)
      (fun i X => (dot3 (hotOnly H i)
        (observedNegativeScore3 (chance N) (kernel B Y) (field B Y) X))^2) X) =
      fun X => AngleMix.numerator (chance N) (kernel B Y)
        (fun i _ => (H i 0)^2) X *
          (AngleMix.posterior (chance N) (kernel B Y)
            (fun i X => (field B Y i X) 0) X)^2 := by
    funext X
    simp [AngleMix.numerator, dot3, observedNegativeScore3, hotOnly,
      TriEntropy.kernel, TriEntropy.field, Fin.sum_univ_succ]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [heq]
  change (∫ X : Point, AngleMix.numerator (chance N)
      (fun i X => normal (B i) (Y i) X) (fun i _ => (H i 0)^2) X *
      (AngleMix.posterior (chance N) (fun i X => normal (B i) (Y i) X)
        (fun i X => score (B i) (Y i) X 0) X)^2) ≤ 207/100*L
  nlinarith [hn]

end TriGauss
end
end Landau.Sharp
