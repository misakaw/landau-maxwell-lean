module
public import Sharp.Beryl29Signal
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Beryl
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
open scoped BigOperators
open Arch (raw units raw_upper raw_floor)
open Keel (low high)
variable {b : Fin d} {W B : ℝ}
open Glide (Packet)
variable {μ : Measure (Space d)} {G : ℕ → Grid T} {a : ℕ → ℝ}
open Vista (travelTime loadAt spreadAt coldAt)
open Vane (packet sequence)
variable {A D r H : ℝ}
open Landau.Paper Landau.Paper.TwoBeamAudit

/-- The unpriced observed action is tested at a single input label.
There is no cloud and no restriction on the size of that label. -/
def Initial (k : Fin d) (x : Space d) (T δ : ℝ) :=
  ∀ (G : ℕ → Grid T), Arch.Small T G → ∀ a : ℕ → ℝ,
    (∀ n, a n ∈ Ioc 0 (scale T)) → Tendsto a atTop (𝓝 0) → ∀ ε, 0 < ε →
      ∀ᶠ n in atTop, (sequence k x δ G a n).cost k ≤ bound T k x + ε

theorem combine (hs : Standard J.start) (hu : Strip d T (diffusivity J.start k) v)
    (hi : ∀ x, Initial k x T (diffusivity J.start k)) : Arch.AtZero J k T v := by
  intro G hg a ha h₀ ε he
  let δ := diffusivity J.start k
  have hp : 0 < price d δ T := hu.fpos
  let r := ε / price d δ T
  have hr : 0 < r := div_pos he hp
  have hh (i : ι) := hi (J.z i) G hg a ha h₀ r hr
  filter_upwards [eventually_all.mpr hh] with n hn
  have hd := hu.dim
  have hj := (Rectangle.small hd).1
  let z := Vista.lead (beta d) (travelTime T) (scale T)
  have hw : (∑ i, J.p i*(z*(loadAt k T (J.z i)/(1+beta d))+ε)) = Vista.bill d T v + ε := by
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,J.total,one_mul]
    congr 1
    have he' : (∑ i, J.p i*(z*(loadAt k T (J.z i)/(1+beta d)))) =
        z*((∑ i, J.p i*loadAt k T (J.z i))/(1+beta d)) := by
      rw [Finset.sum_div,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [he',hu.load_sum hs,mul_div_cancel_left₀ _ (by positivity)]
    rfl
  rw [← hw,Arch.signal,Sway.average,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (J.positive i).le
  have hb := mul_le_mul_of_nonneg_left (hn i) hp.le
  rw [mul_add,show price d δ T*r = ε from mul_div_cancel₀ _ hp.ne'] at hb
  rw [paths_value]
  exact hb.trans (add_le_add (price_bound hu k (J.z i)) le_rfl)

theorem of_labels [NeZero d] (hd : 4 ≤ d)
    (hi : ∀ k : Fin d, ∀ T δ v, Strip d T δ v → ∀ x, Initial k x T δ)
    (hp : ∀ k : Fin d, ∀ T δ v, Strip d T δ v → Keel.Corners k T δ) :
    allTimes d = (d:ℝ≥0∞)+1 :=
  Keel.of_corners hd (fun _ _ _ hs k _ T v hu => combine hs hu (hi k T _ v hu)) hp

#print axioms combine
#print axioms of_labels

end Beryl
end
end Landau.Sharp
