module
public import Sharp.TriGauss28PosteriorMixedColdBias
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace TriEntropy
open TriBayes TriGauss AngleMix TriMoment TriMoment.Rotation

theorem moments : TriEntropy.Moments := by
  constructor
  · intro N B P L h hp hL hvar Y H V hH2 hH4
    have hc := TriEntropy.Proper.cost_integral h Y V hp
    have hn := TriGauss.hot_feedback_noise_bound h hL hvar Y H V hH2 hH4
    exact TriGauss.Proper.feedback_bound h Y (hotOnly H) V hp
      (le_of_eq hc) hn
  · intro N B P s L h hp hs hL htrace Y H V hH4
    have hc := TriEntropy.Proper.cost_integral h Y V hp
    have hn := TriGauss.cold_feedback_noise_bound h hs hL htrace Y H V hH4
    have hn' : (∫ X : Point3, AngleMix.numerator (chance N) (kernel B Y)
        (fun i X => (TriGauss.feedbackNoise3 (chance N) (kernel B Y) (coldOnly H)
          (field B Y) i X)^2) X) ≤ 28*s*L := by nlinarith [hn]
    exact TriGauss.Proper.feedback_bound h Y (coldOnly H) V hp
      (le_of_eq hc) hn'
  · intro N B L h hL hvar Y H V hH2 hH4
    have hz : ∀ _i : Draw N, ((0 : TriGauss.Mat).IsSymm) := by
      intro _i
      exact TriEntropy.zero_symmetric _i
    have hc := TriEntropy.Proper.cost_integral h Y V (P := fun _ => 0) hz
    have hn := TriGauss.hot_bias_score_bound h hL hvar Y H V hH2 hH4
    exact TriGauss.Proper.bias_bound h Y (hotOnly H) V
      (le_of_eq hc) hn
  · intro N B L h hL htrace Y H V hH0 hH
    have hz : ∀ _i : Draw N, ((0 : TriGauss.Mat).IsSymm) := by
      intro _i
      exact TriEntropy.zero_symmetric _i
    have hc := TriEntropy.Proper.cost_integral h Y V (P := fun _ => 0) hz
    have hn := TriGauss.cold_bias_score_bound h hL htrace Y H V hH0 hH
    exact TriGauss.Proper.bias_bound h Y H V (le_of_eq hc) hn

end TriEntropy
end
end Landau.Sharp
