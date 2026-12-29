module
public import Sharp.PeakRotate28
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

theorem invariant {k l : Fin m} (x : Point m d) (hkl : k ≠ l) (θ : ℝ) :
    cov (rotatePoint x k l θ) = cov x := by
  funext i j
  exact labelRotate_dot hkl θ (rowCoord x i) (rowCoord x j)

theorem fill_one [NeZero d] {x : Point m d} (hx : Valid x)
    {k : Fin m} (hkzero : x.1 k = 0) (S : Finset (Fin m))
    (hprev : PositiveOn x S) (U : Set (Point m d)) (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ y : Point m d, y ∈ U ∧ Valid y ∧ cov y = cov x ∧ PositiveOn y (insert k S) := by
  classical
  have hpivot : ∃ l, 0 < x.1 l := by
    by_contra hn
    push Not at hn
    have hz : ∀ l, x.1 l = 0 := fun l => le_antisymm (hn l) (hx.nonneg l)
    have hsum : (∑ l, x.1 l) = 0 := by simp [hz]
    rw [hx.total] at hsum
    norm_num at hsum
  obtain ⟨l,hl⟩ := hpivot
  have hkl : l ≠ k := by
    intro heq
    subst k
    rw [hkzero] at hl
    linarith
  have hzroot : massCoord x k = 0 := by
    simp [massCoord,hkzero]
  have hrootl : 0 < massCoord x l := Real.sqrt_pos.mpr hl
  let u : ℕ → Point m d := fun n => rotatePoint x l k (smallAngle n)
  have hrot0 : Tendsto (fun θ : ℝ => rotatePoint x l k θ) (𝓝 0) (𝓝 x) := by
    have hca : ContinuousAt (fun θ : ℝ => rotatePoint x l k θ) 0 :=
      (rotatePoint_continuous x l k).continuousAt
    have h := hca.tendsto
    rw [rotatePoint_zero hx] at h
    exact h
  have hu : Tendsto u atTop (𝓝 x) := by
    simpa [u,Function.comp_def] using hrot0.comp smallAngle_tendsto
  have hopen : ∀ᶠ n in atTop, u n ∈ U := hu.eventually (hU.mem_nhds hxU)
  have hpositive : ∀ᶠ n in atTop, PositiveOn (u n) S :=
    positiveOn_eventually hu S hprev
  have hcos : ∀ᶠ n in atTop, 0 ≤ Real.cos (smallAngle n) := by
    have hh := smallAngle_tendsto.eventually (Iio_mem_nhds (half_pos Real.pi_pos))
    filter_upwards [hh] with n hn
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [smallAngle_pos n],hn.le⟩
  have hupper : ∀ᶠ n in atTop, smallAngle n < Real.pi/2 :=
    smallAngle_tendsto.eventually (Iio_mem_nhds (half_pos Real.pi_pos))
  obtain ⟨n,hboth⟩ := ((hopen.and hpositive).and hcos).and hupper |>.exists
  rcases hboth with ⟨⟨⟨huU,huPos⟩,huCos⟩,huUpper⟩
  have htr := rotate_zero_mass_nonneg hkl hzroot hrootl
    (fun q => Real.sqrt_nonneg _) (Real.sin_pos_of_pos_of_lt_pi (smallAngle_pos n)
      (by linarith [huUpper, half_pos Real.pi_pos])) huCos
  let y := u n
  have hyvalid : Valid y := rotatePoint_valid hx hkl (smallAngle n) htr.1
  have hnew : 0 < y.1 k := by
    dsimp [y,u]
    exact sq_pos_of_pos htr.2
  refine ⟨y,huU,hyvalid,invariant x hkl _,?_⟩
  intro q hq
  rcases Finset.mem_insert.mp hq with heq | hq
  · simpa [heq] using hnew
  · exact huPos q hq

theorem fill [NeZero d] {x : Point m d} (hx : Valid x)
    (U : Set (Point m d)) (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ y : Point m d, y ∈ U ∧ Valid y ∧ cov y = cov x ∧ ∀ k, 0 < y.1 k := by
  classical
  have haux : ∀ S : Finset (Fin m), ∀ x : Point m d, Valid x → x ∈ U →
      ∃ y : Point m d, y ∈ U ∧ Valid y ∧ cov y = cov x ∧ PositiveOn y S := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        intro x hx hxU
        exact ⟨x,hxU,hx,rfl,by simp [PositiveOn]⟩
    | @insert k S hk ih =>
        intro x hx hxU
        obtain ⟨y,hyU,hy,hc,hpos⟩ := ih x hx hxU
        by_cases hzero : y.1 k = 0
        · obtain ⟨z,hzU,hz,he,hzpos⟩ :=
            fill_one hy hzero S hpos U hU hyU
          exact ⟨z,hzU,hz,he.trans hc,hzpos⟩
        · have hpk : 0 < y.1 k := lt_of_le_of_ne (hy.nonneg k) (Ne.symm hzero)
          refine ⟨y,hyU,hy,hc,?_⟩
          intro j hj
          rcases Finset.mem_insert.mp hj with h | h
          · simpa [h] using hpk
          · exact hpos j h
  obtain ⟨y,hyU,hy,hc,hpos⟩ := haux Finset.univ x hx hxU
  exact ⟨y,hyU,hy,hc,fun k => hpos k (Finset.mem_univ k)⟩

#print axioms fill

end Fixed
end Peak
end
end Landau.Sharp
