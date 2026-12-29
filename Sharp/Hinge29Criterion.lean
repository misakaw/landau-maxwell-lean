module
public import Sharp.Hinge29Bound
public import Sharp.Beryl29Endpoints
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Hinge
variable {d : ℕ}

open Flex (Mat)
open Rim (Orth orbit)
open Matrix (vecMulVec)
open Roll (blade turn unit)
open scoped Matrix
variable {A B O Q : Mat d} {x u z : Space d} {i j k : Fin d}
    {a b c t h s r α : ℝ}
open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Intrinsic
variable {T ξ l θ δ : ℝ}
open Roll (Draw Pair Sign cold coldAngle hot hotAngle)
open Branch (Word Mesh)
variable {g : Grid T} {m : Mesh d T} {w : m.Words} {n N : ℕ}
open Arch (time amount)
open Vista (hotAt coldAt normFactor)
open Flex (HasMatDerivAt HasPointDerivAt)
open scoped BigOperators
open Keel (vertex skeleton)
variable {D : Space d} {v : ℝ} {G : ℕ → Grid T}
open Vista (Strip)
open Landau.Paper Landau.Paper.TwoBeamAudit

theorem choose_cold (k : Fin d) (g : Grid T) (δ ξ a b : ℝ) (D : Space d) :
    ∃ c, (𝔼 p, average k g δ ξ a b D p) ≤ average k g δ ξ a b D c := by
  let _ : Nonempty (Fin d) := ⟨k⟩
  let F := average k g δ ξ a b D
  obtain ⟨c,_,hc⟩ := Finset.exists_max_image Finset.univ F Finset.univ_nonempty
  refine ⟨c,?_⟩
  exact (Finset.expect_le_expect (fun i hi => hc i hi)).trans_eq
    (Fintype.expect_const (ι:=Word g.size (Pair d)) (F c))

/-- A sufficient test on the sign average, for every deterministic
sequence of cold words. It is not asserted to be necessary. -/
def SignTest (k : Fin d) (T δ a b : ℝ) (D : Space d) :=
  ∀ (G : ℕ → Grid T), Arch.Small T G → ∀ (u : ℕ → ℝ) (ξ : ℝ),
    (∀ n, u n ∈ Ioc 0 (scale T)) → ξ ∈ Ioc 0 (scale T) →
    Tendsto u atTop (𝓝 ξ) → ∀ c : ∀ n, Word (G n).size (Pair d), ∀ ε, 0 < ε →
      ∀ᶠ n in atTop, average k (G n) δ (u n) a b D (c n) ≤ 5/4+ε

theorem SignTest.target (hs : SignTest k T δ a b D) (hu : Strip d T δ v) :
    Keel.Target k T δ (split k a b) D := by
  intro G hg u ξ hx hξ ht ε he
  choose c hc using fun n => choose_cold k (G n) δ (u n) a b D
  filter_upwards [hs G hg u ξ hx hξ ht c ε he] with n hn
  have hn' : u n ∈ Ioo (0:ℝ) 1 :=
    ⟨(hx n).1,(hx n).2.trans_lt (scale_valid hu.time).2⟩
  rw [bound_eq hu.dim hu.time (Ioc_subset_Icc_self hu.range) hn']
  exact (hc n).trans hn

theorem corners (hu : Strip d T δ v) (ha : 0 ≤ a)
    (hs : ∀ i, i ≠ k → SignTest k T δ a b (vertex k δ i)) :
    Keel.Corners k T δ :=
  ⟨split k a b,by simpa [split] using ha,fun i hi => (hs i hi).target hu⟩

theorem of_sign_test [NeZero d] (hd : 4 ≤ d)
    (hi : ∀ k : Fin d, ∀ T δ v, Strip d T δ v → ∀ x, Beryl.Limit k x T δ)
    (hp : ∀ k : Fin d, ∀ T δ v, Strip d T δ v → ∃ a b : ℝ, 0 ≤ a ∧
      ∀ i, i ≠ k → SignTest k T δ a b (vertex k δ i)) :
    allTimes d = (d:ℝ≥0∞)+1 := by
  refine Beryl.of_endpoints hd hi (fun k T δ v hu => ?_)
  obtain ⟨a,b,ha,h⟩ := hp k T δ v hu
  exact corners hu ha h

#print axioms SignTest.target
#print axioms of_sign_test

end Hinge
end
end Landau.Sharp
