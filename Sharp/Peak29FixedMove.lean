module
public import Sharp.Peak29FixedMass
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Peak

open Landau.Velocity.Atom

variable {m d : ℕ}

namespace Fixed
open Landau.Dynamics
variable {t a b c r δ : ℝ} {ν : Curve d} {x : Point m d}

theorem move_one [NeZero d] {x : Point m d}
    (hx : Valid x) (hpos : ∀ q, 0 < x.1 q)
    {k l : Fin m} (hkl : k ≠ l)
    (hcollision : ∀ i, wedge x k l i = 0)
    (hthird : ∃ j, j ≠ k ∧ j ≠ l ∧ ∃ i, wedge x k j i ≠ 0)
    (T : Finset (Fin m × Fin m)) (hprev : SeparatedOn x T)
    (U : Set (Point m d)) (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ y : Point m d, y ∈ U ∧ Valid y ∧ cov y = cov x ∧
      (∀ q, 0 < y.1 q) ∧ SeparatedOn y (insert (k,l) T) := by
  classical
  obtain ⟨j,hjk,hjl,i,hcross⟩ := hthird
  have hkj : k ≠ j := hjk.symm
  have hlj : l ≠ j := hjl.symm
  let u : ℕ → Point m d := fun n => rotatePoint x l j (smallAngle n)
  have hrot0 : Tendsto (fun θ : ℝ => rotatePoint x l j θ) (𝓝 0) (𝓝 x) := by
    have hca : ContinuousAt (fun θ : ℝ => rotatePoint x l j θ) 0 :=
      (rotatePoint_continuous x l j).continuousAt
    have h := hca.tendsto
    rw [rotatePoint_zero hx] at h
    exact h
  have hu : Tendsto u atTop (𝓝 x) := by
    simpa [u,Function.comp_def] using hrot0.comp smallAngle_tendsto
  have hopen : ∀ᶠ n in atTop, u n ∈ U := hu.eventually (hU.mem_nhds hxU)
  have hprior : ∀ᶠ n in atTop, SeparatedOn (u n) T := separatedOn_eventually hu T hprev
  have hmass : ∀ᶠ n in atTop, ∀ q, 0 < labelRotate l j (smallAngle n) (massCoord x) q :=
    rotateMass_positive_eventually hpos
  have hupper : ∀ᶠ n in atTop, smallAngle n < Real.pi/2 :=
    smallAngle_tendsto.eventually (Iio_mem_nhds (half_pos Real.pi_pos))
  obtain ⟨n,hboth⟩ := ((hopen.and hprior).and hmass).and hupper |>.exists
  rcases hboth with ⟨⟨⟨hyU,hyprior⟩,hymass⟩,hyupper⟩
  have hsin : 0 < Real.sin (smallAngle n) :=
    Real.sin_pos_of_pos_of_lt_pi (smallAngle_pos n)
      (by linarith [hyupper,half_pos Real.pi_pos])
  have hyvalid : Valid (u n) := rotatePoint_valid hx hlj (smallAngle n)
    (fun q => (hymass q).le)
  have hnewWedge : wedge (u n) k l i ≠ 0 := by
    have hnew : 0 ≤ Real.cos (smallAngle n) * massCoord x l -
        Real.sin (smallAngle n) * massCoord x j := by
      rw [← labelRotate_at_a]
      exact (hymass l).le
    have hnewAt := rotatePoint_wedge (i := i) hkl hkj (smallAngle n)
      hnew
    rw [hcollision i] at hnewAt
    have hcoef : massCoord x j * x.2 k i - massCoord x k * x.2 j i ≠ 0 := by
      intro hzero
      apply hcross
      unfold wedge
      linarith
    rw [hnewAt]
    simpa using mul_ne_zero hsin.ne' hcoef
  refine ⟨u n,hyU,hyvalid,invariant x hlj _,?_,?_⟩
  · intro q
    have hq := hymass q
    dsimp [u] at hq ⊢
    exact sq_pos_of_pos hq
  · intro q hq
    rcases Finset.mem_insert.mp hq with heq | hqT
    · have heq' : q = (k,l) := heq
      subst q
      exact ⟨hkl,i,hnewWedge⟩
    · exact hyprior q hqT

theorem separate [NeZero d] {x : Point m d} (hx : Valid x)
    (hpos : ∀ q, 0 < x.1 q) (U : Set (Point m d)) (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ y : Point m d, y ∈ U ∧ Valid y ∧ cov y = cov x ∧
      (∀ q, 0 < y.1 q) ∧ Separated y := by
  classical
  let pairs : Finset (Fin m × Fin m) := Finset.univ.filter fun q => q.1 ≠ q.2
  have haux : ∀ T : Finset (Fin m × Fin m),
      (∀ r ∈ T, r.1 ≠ r.2) → ∀ x : Point m d, Valid x →
      (∀ q, 0 < x.1 q) → x ∈ U →
      ∃ y : Point m d, y ∈ U ∧ Valid y ∧ cov y = cov x ∧ (∀ q, 0 < y.1 q) ∧ SeparatedOn y T := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        intro hT x hx hpos hxU
        exact ⟨x,hxU,hx,rfl,hpos,by simp [SeparatedOn]⟩
    | @insert q T hq ih =>
        intro hT x hx hpos hxU
        have hqdist : q.1 ≠ q.2 := hT q (Finset.mem_insert_self q T)
        have hTold : ∀ r ∈ T, r.1 ≠ r.2 := by
          intro r hr
          exact hT r (Finset.mem_insert_of_mem hr)
        obtain ⟨y,hyU,hy,hc,hypos,hprior⟩ := ih hTold x hx hpos hxU
        by_cases hqgood : ∃ i, wedge y q.1 q.2 i ≠ 0
        · obtain ⟨i,hi⟩ := hqgood
          refine ⟨y,hyU,hy,hc,hypos,?_⟩
          intro r hr
          rcases Finset.mem_insert.mp hr with heq | hrT
          · subst r
            exact ⟨hqdist,i,hi⟩
          · exact hprior r hrT
        · have hcollision : ∀ i, wedge y q.1 q.2 i = 0 := by
            intro i
            by_contra hi
            exact hqgood ⟨i,hi⟩
          obtain ⟨j,hjk,hjl,i,hi⟩ :=
            exists_third_for_colliding_pair hy hypos hcollision
          obtain ⟨z,hzU,hz,he,hzpos,hzsep⟩ :=
            move_one hy hypos
              hqdist hcollision
              ⟨j,hjk,hjl,i,hi⟩ T hprior U hU hyU
          exact ⟨z,hzU,hz,he.trans hc,hzpos,hzsep⟩
  have hpairs : ∀ r ∈ pairs, r.1 ≠ r.2 := by
    intro r hr
    exact (Finset.mem_filter.mp hr).2
  obtain ⟨y,hyU,hy,hc,hypos,hysep⟩ := haux pairs hpairs x hx hpos hxU
  refine ⟨y,hyU,hy,hc,hypos,?_⟩
  intro k l hkl
  have hmem : (k,l) ∈ pairs := by
    simp [pairs,hkl]
  exact (hysep (k,l) hmem).2

#print axioms separate

end Fixed
end Peak
end
end Landau.Sharp
