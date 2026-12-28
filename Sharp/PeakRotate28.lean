module
public import Sharp.PeakLaw28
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

/-- The Euclidean scalar product on label-coordinate arrays. -/
def labelDot (u v : Fin m → ℝ) : ℝ := ∑ k, u k * v k

/-- A Givens rotation of two label coordinates. -/
def labelRotate (a b : Fin m) (θ : ℝ) (u : Fin m → ℝ) : Fin m → ℝ := fun k =>
  if k = a then Real.cos θ * u a - Real.sin θ * u b
  else if k = b then Real.sin θ * u a + Real.cos θ * u b
  else u k

def massCoord (x : Point m d) : Fin m → ℝ := fun k => Real.sqrt (x.1 k)

def rowCoord (x : Point m d) (i : Fin d) : Fin m → ℝ := fun k => x.2 k i

theorem massCoord_pos {x : Point m d} (hp : ∀ k, 0 < x.1 k) (k : Fin m) :
    0 < massCoord x k := Real.sqrt_pos.mpr (hp k)

def rotatePoint (x : Point m d) (a b : Fin m) (θ : ℝ) : Point m d :=
  (fun k => (labelRotate a b θ (massCoord x) k)^2,
    fun k i => labelRotate a b θ (rowCoord x i) k)

def wedge (x : Point m d) (k l : Fin m) (i : Fin d) : ℝ :=
  massCoord x k * x.2 l i - massCoord x l * x.2 k i

theorem labelRotate_at_a {a b : Fin m} (θ : ℝ)
    (u : Fin m → ℝ) :
    labelRotate a b θ u a = Real.cos θ * u a - Real.sin θ * u b := by
  simp [labelRotate]

theorem labelRotate_at_b {a b : Fin m} (hab : a ≠ b) (θ : ℝ)
    (u : Fin m → ℝ) :
    labelRotate a b θ u b = Real.sin θ * u a + Real.cos θ * u b := by
  simp [labelRotate, hab.symm]

theorem labelRotate_else {a b k : Fin m} (hak : k ≠ a) (hbk : k ≠ b)
    (θ : ℝ) (u : Fin m → ℝ) : labelRotate a b θ u k = u k := by
  simp [labelRotate, hak, hbk]

theorem labelRotate_dot {a b : Fin m} (hab : a ≠ b) (θ : ℝ)
    (u v : Fin m → ℝ) :
    labelDot (labelRotate a b θ u) (labelRotate a b θ v) = labelDot u v := by
  classical
  unfold labelDot
  have hsum (f : Fin m → ℝ) :
      (∑ k, f k) = f a + f b + ∑ k ∈ Finset.univ.erase a |>.erase b, f k := by
    have hmem : b ∈ Finset.univ.erase a := by simp [hab.symm]
    have h₁ := Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)
    have h₂ := Finset.add_sum_erase (Finset.univ.erase a) f hmem
    rw [← h₁, ← h₂]
    simp only [Finset.mem_erase, Finset.mem_univ] at *
    ring
  rw [hsum (fun k => labelRotate a b θ u k * labelRotate a b θ v k),
    hsum (fun k => u k * v k)]
  have hrest :
      (∑ k ∈ (Finset.univ.erase a).erase b,
        labelRotate a b θ u k * labelRotate a b θ v k) =
      (∑ k ∈ (Finset.univ.erase a).erase b, u k * v k) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkb : k ≠ b := (Finset.mem_erase.mp hk).1
    have hka : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [labelRotate,hka,hkb]
  rw [hrest]
  have hba : b ≠ a := hab.symm
  simp [labelRotate, hba]
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  linear_combination (u a * v a) * htrig + (u b * v b) * htrig

theorem rotatePoint_continuous (x : Point m d) (a b : Fin m) :
    Continuous (fun θ : ℝ => rotatePoint x a b θ) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro k
    change Continuous (fun θ => (labelRotate a b θ (massCoord x) k)^2)
    unfold labelRotate
    split_ifs <;> fun_prop
  · apply continuous_pi
    intro k
    apply continuous_pi
    intro i
    unfold labelRotate
    split_ifs <;> fun_prop

theorem rotatePoint_zero {x : Point m d} (hx : Valid x) (a b : Fin m) :
    rotatePoint x a b 0 = x := by
  apply Prod.ext
  · funext k
    by_cases hka : k = a
    · subst k
      simp [rotatePoint,labelRotate,massCoord,Real.cos_zero,Real.sin_zero,
        Real.sq_sqrt (hx.nonneg a)]
    · by_cases hkb : k = b
      · subst k
        simp [rotatePoint,labelRotate,massCoord,Real.cos_zero,Real.sin_zero,hka,
          Real.sq_sqrt (hx.nonneg b)]
      · simp [rotatePoint,labelRotate,massCoord,Real.cos_zero,Real.sin_zero,hka,hkb,
          Real.sq_sqrt (hx.nonneg k)]
  · funext k i
    by_cases hka : k = a
    · subst k
      simp [rotatePoint,labelRotate,rowCoord,Real.cos_zero,Real.sin_zero]
    · by_cases hkb : k = b
      · subst k
        simp [rotatePoint,labelRotate,rowCoord,Real.cos_zero,Real.sin_zero,hka]
      · simp [rotatePoint,labelRotate,rowCoord,Real.cos_zero,Real.sin_zero,hka,hkb]

theorem rotatePoint_wedge {x : Point m d} {k l j : Fin m} {i : Fin d}
    (hkl : k ≠ l) (hkj : k ≠ j) (θ : ℝ)
    (hnew : 0 ≤ Real.cos θ * massCoord x l - Real.sin θ * massCoord x j) :
    wedge (rotatePoint x l j θ) k l i =
      Real.cos θ * wedge x k l i +
        Real.sin θ * (massCoord x j * x.2 k i - massCoord x k * x.2 j i) := by
  have hmk : massCoord (rotatePoint x l j θ) k = massCoord x k := by
    change Real.sqrt ((labelRotate l j θ (massCoord x) k)^2) = massCoord x k
    rw [labelRotate_else hkl hkj]
    exact (Real.sqrt_sq_eq_abs _).trans (abs_of_nonneg (Real.sqrt_nonneg _))
  have hml : massCoord (rotatePoint x l j θ) l =
      Real.cos θ * massCoord x l - Real.sin θ * massCoord x j := by
    change Real.sqrt ((labelRotate l j θ (massCoord x) l)^2) =
      Real.cos θ * massCoord x l - Real.sin θ * massCoord x j
    rw [labelRotate_at_a]
    exact (Real.sqrt_sq_eq_abs _).trans (abs_of_nonneg hnew)
  have hyl : (rotatePoint x l j θ).2 l i =
      Real.cos θ * x.2 l i - Real.sin θ * x.2 j i := by
    simp [rotatePoint,labelRotate_at_a,rowCoord]
  have hyk : (rotatePoint x l j θ).2 k i = x.2 k i := by
    simp [rotatePoint,labelRotate_else hkl hkj,rowCoord]
  rw [wedge, hmk, hml, hyl, hyk, wedge]
  ring

theorem rotate_zero_mass_nonneg {x : Point m d} {k l : Fin m} {θ : ℝ}
    (hkl : l ≠ k) (hzero : massCoord x k = 0) (hpivot : 0 < massCoord x l)
    (hnonneg : ∀ q, 0 ≤ massCoord x q)
    (hsin : 0 < Real.sin θ) (hcos : 0 ≤ Real.cos θ) :
    (∀ q, 0 ≤ labelRotate l k θ (massCoord x) q) ∧
      0 < labelRotate l k θ (massCoord x) k := by
  constructor
  · intro q
    by_cases hql : q = l
    · subst q
      rw [labelRotate_at_a]
      simpa [hzero] using mul_nonneg hcos hpivot.le
    · by_cases hqk : q = k
      · subst q
        rw [labelRotate_at_b hkl]
        simpa [hzero] using mul_nonneg hsin.le hpivot.le
      · rw [labelRotate_else hql hqk]
        exact hnonneg q
  · rw [labelRotate_at_b hkl]
    simpa [hzero] using mul_pos hsin hpivot

theorem rotatePoint_valid {d : ℕ} [NeZero d] {x : Point m d}
    (hx : Valid x) {a b : Fin m} (hab : a ≠ b) (θ : ℝ)
    (hp : ∀ k, 0 ≤ labelRotate a b θ (massCoord x) k) :
    Valid (rotatePoint x a b θ) := by
  classical
  have hsqrt (k : Fin m) :
      Real.sqrt ((labelRotate a b θ (massCoord x) k)^2) =
        labelRotate a b θ (massCoord x) k :=
    Real.sqrt_sq_eq_abs _ ▸ abs_of_nonneg (hp k)
  have hmass : labelDot (massCoord x) (massCoord x) = 1 := by
    unfold labelDot massCoord
    calc
      (∑ k, Real.sqrt (x.1 k) * Real.sqrt (x.1 k)) = ∑ k, x.1 k := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Real.mul_self_sqrt (hx.nonneg k)]
      _ = 1 := hx.total
  have hcenter (i : Fin d) :
      labelDot (massCoord x) (rowCoord x i) = 0 := by
    unfold labelDot massCoord rowCoord
    simpa [mul_comm] using hx.centered i
  have hrow (i j : Fin d) :
      labelDot (rowCoord x i) (rowCoord x j) = cov x i j := by
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact sq_nonneg _
  · change ∑ k, (labelRotate a b θ (massCoord x) k)^2 = 1
    simpa [labelDot, pow_two] using (labelRotate_dot hab θ
      (massCoord x) (massCoord x)).trans hmass
  · intro i
    simp only [rotatePoint, hsqrt]
    change labelDot (labelRotate a b θ (massCoord x))
      (labelRotate a b θ (rowCoord x i)) = 0
    rw [labelRotate_dot hab, hcenter]
  · intro i j hij
    change labelDot (labelRotate a b θ (rowCoord x i))
      (labelRotate a b θ (rowCoord x j)) = 0
    rw [labelRotate_dot hab]
    exact hx.diagonal i j hij
  · calc
      (∑ i, temp (rotatePoint x a b θ) i) =
          ∑ i, labelDot (labelRotate a b θ (rowCoord x i))
            (labelRotate a b θ (rowCoord x i)) := by
              apply Finset.sum_congr rfl
              intro i hi
              rfl
      _ = ∑ i, labelDot (rowCoord x i) (rowCoord x i) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [labelRotate_dot hab]
      _ = ∑ i, temp x i := by
          apply Finset.sum_congr rfl
          intro i hi
          rfl
      _ = d := hx.trace

def Separated (x : Point m d) : Prop :=
  ∀ k l : Fin m, k ≠ l →
    ∃ i : Fin d, massCoord x k * x.2 l i - massCoord x l * x.2 k i ≠ 0

/-- Turn a valid point with positive masses and separated labels into its
actual finite cloud. -/
noncomputable def cloudOfPoint (x : Point m d) (hx : Valid x)
    (hp : ∀ k, 0 < x.1 k) (hsep : Separated x) : Cloud (Fin m) d where
  z := fun k i => x.2 k i / massCoord x k
  p := x.1
  distinct := by
    intro k l hkl
    by_contra hneq
    obtain ⟨i,hi⟩ := hsep k l hneq
    have hz : x.2 k i / massCoord x k = x.2 l i / massCoord x l := by
      have hz0 := congrFun hkl i
      change x.2 k i / massCoord x k = x.2 l i / massCoord x l at hz0
      exact hz0
    have hk := massCoord_pos hp k
    have hl := massCoord_pos hp l
    apply hi
    apply (div_eq_div_iff hk.ne' hl.ne').mp at hz
    nlinarith [hz]
  positive := hp
  total := hx.total

theorem cloudOfPoint_standard {d : ℕ} [NeZero d] {x : Point m d}
    (hx : Valid x) (hp : ∀ k, 0 < x.1 k) (hsep : Separated x) :
    Standard (cloudOfPoint x hx hp hsep).start := by
  classical
  let A := cloudOfPoint x hx hp hsep
  have hroot (k : Fin m) : 0 < massCoord x k := Real.sqrt_pos.mpr (hp k)
  have hsquare (k : Fin m) : massCoord x k ^ 2 = x.1 k :=
    Real.sq_sqrt (hx.nonneg k)
  refine ⟨A.start_second, A.start_prob, ?_, ?_, ?_⟩
  · intro i
    rw [firstMoment,A.integral_start]
    simp only [A,cloudOfPoint]
    calc
      (∑ k, x.1 k * (x.2 k i / massCoord x k)) =
          ∑ k, massCoord x k * x.2 k i := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [← hsquare k]
        field_simp [ne_of_gt (hroot k)]
      _ = 0 := by simpa [massCoord,rowCoord,labelDot,mul_comm] using hx.centered i
  · intro i j hij
    rw [rawMoment,A.integral_start]
    simp only [A,cloudOfPoint]
    have hzero : ∑ k, x.2 k i * x.2 k j = 0 := by
      simpa [cov,rowCoord,labelDot] using hx.diagonal i j hij
    calc
      (∑ k, x.1 k * ((x.2 k i / massCoord x k) * (x.2 k j / massCoord x k))) =
          ∑ k, x.2 k i * x.2 k j := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [← hsquare k]
        field_simp [ne_of_gt (hroot k)]
      _ = 0 := hzero
  · calc
      (∑ i, Landau.Velocity.diagonal A.start i) = ∑ i, temp x i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Landau.Velocity.diagonal,rawMoment,A.integral_start]
        simp only [A,cloudOfPoint]
        calc
          (∑ k, x.1 k * ((x.2 k i / massCoord x k) *
              (x.2 k i / massCoord x k))) =
              ∑ k, (x.2 k i)^2 := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [← hsquare k]
            field_simp [ne_of_gt (hroot k)]
          _ = temp x i := by simp [temp,cov,pow_two]
      _ = d := hx.trace

theorem code_cloudOfPoint {x : Point m d} (hx : Valid x)
    (hp : ∀ k, 0 < x.1 k) (hsep : Separated x) :
    code (cloudOfPoint x hx hp hsep) = x := by
  apply Prod.ext
  · rfl
  · funext k i
    simp only [code,cloudOfPoint,Pi.smul_apply,smul_eq_mul]
    have hs : 0 < massCoord x k := massCoord_pos hp k
    dsimp [massCoord]
    calc
      Real.sqrt (x.1 k) * (x.2 k i / Real.sqrt (x.1 k)) =
          Real.sqrt (x.1 k) * (Real.sqrt (x.1 k))⁻¹ * x.2 k i := by ring
      _ = x.2 k i := by
        rw [mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hp k))), one_mul]

theorem approachable_of_valid_pos_sep {d : ℕ} [NeZero d] {x : Point m d}
    (hx : Valid x) (hp : ∀ k, 0 < x.1 k) (hsep : Separated x) : Approachable x := by
  let A := cloudOfPoint x hx hp hsep
  have hstd : Standard A.start := by simpa [A] using cloudOfPoint_standard hx hp hsep
  refine ⟨fun _ => A, fun _ => hstd, ?_⟩
  simp [A, code_cloudOfPoint hx hp hsep]

theorem positive_eventually {u : ℕ → Point m d} {x : Point m d}
    (hlim : Tendsto u atTop (𝓝 x)) (hp : ∀ k, 0 < x.1 k) :
    ∀ᶠ n in atTop, ∀ k, 0 < (u n).1 k := by
  rw [eventually_all]
  intro k
  have heval : Continuous (fun y : Point m d => y.1 k) := by fun_prop
  exact (heval.continuousAt.tendsto.comp hlim).eventually (Ioi_mem_nhds (hp k))

theorem separated_eventually {u : ℕ → Point m d} {x : Point m d}
    (hlim : Tendsto u atTop (𝓝 x)) (hsep : Separated x) :
    ∀ᶠ n in atTop, Separated (u n) := by
  classical
  change ∀ᶠ n in atTop, ∀ k l, k ≠ l →
    ∃ i, wedge (u n) k l i ≠ 0
  rw [eventually_all]
  intro k
  rw [eventually_all]
  intro l
  by_cases hkl : k ≠ l
  · obtain ⟨i,hi⟩ := hsep k l hkl
    have heval : Continuous (fun y : Point m d => wedge y k l i) := by
      fun_prop [wedge,massCoord]
    have hconv := heval.continuousAt.tendsto.comp hlim
    filter_upwards [hconv.eventually (isOpen_ne.mem_nhds hi)] with n hn
    intro _
    exact ⟨i,by simpa using hn⟩
  · filter_upwards [] with n
    intro h
    exact (hkl h).elim

def smallAngle (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem smallAngle_pos (n : ℕ) : 0 < smallAngle n := by
  unfold smallAngle
  positivity

theorem smallAngle_tendsto : Tendsto smallAngle atTop (𝓝 (0:ℝ)) := by
  have hden : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
    apply tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1))
    exact tendsto_natCast_atTop_atTop
  convert tendsto_inv_atTop_zero.comp hden using 1
  ext n
  simp [smallAngle, one_div]

theorem exists_smallAngle (P : ℝ → Prop)
    (hP : ∀ᶠ n in atTop, P (smallAngle n)) :
    ∃ θ, 0 < θ ∧ θ < Real.pi/2 ∧ P θ := by
  have hlt : ∀ᶠ n in atTop, smallAngle n < Real.pi/2 :=
    smallAngle_tendsto.eventually (Iio_mem_nhds (half_pos Real.pi_pos))
  obtain ⟨n,hn,hθ⟩ := (hP.and hlt).exists
  exact ⟨smallAngle n,smallAngle_pos n,hθ,hn⟩

def PositiveOn (x : Point m d) (S : Finset (Fin m)) : Prop :=
  ∀ k ∈ S, 0 < x.1 k

def SeparatedOn (x : Point m d) (T : Finset (Fin m × Fin m)) : Prop :=
  ∀ q ∈ T, q.1 ≠ q.2 ∧ ∃ i, wedge x q.1 q.2 i ≠ 0

theorem positiveOn_eventually {u : ℕ → Point m d} {x : Point m d}
    (hlim : Tendsto u atTop (𝓝 x)) (S : Finset (Fin m)) (hp : PositiveOn x S) :
    ∀ᶠ n in atTop, PositiveOn (u n) S := by
  induction S using Finset.induction_on with
  | empty => simp [PositiveOn]
  | @insert k S hk ih =>
    have heval : Continuous (fun y : Point m d => y.1 k) := by fun_prop
    have hcoord := (heval.continuousAt.tendsto.comp hlim).eventually
      (Ioi_mem_nhds (hp k (Finset.mem_insert_self k S)))
    have htail : PositiveOn x S := fun j hj => hp j (Finset.mem_insert_of_mem hj)
    filter_upwards [ih htail,hcoord] with n hn hnk
    intro j hj
    rcases Finset.mem_insert.mp hj with h | h
    · simpa [h] using hnk
    · exact hn j h

theorem separatedOn_eventually {u : ℕ → Point m d} {x : Point m d}
    (hlim : Tendsto u atTop (𝓝 x)) (T : Finset (Fin m × Fin m))
    (hsep : SeparatedOn x T) : ∀ᶠ n in atTop, SeparatedOn (u n) T := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [SeparatedOn]
  | @insert q T hq ih =>
    obtain ⟨hqdist,hqi,hindex⟩ := hsep q (Finset.mem_insert_self q T)
    have heval : Continuous (fun y : Point m d => wedge y q.1 q.2 hqi) := by
      fun_prop [wedge,massCoord]
    have hconv := heval.continuousAt.tendsto.comp hlim
    have hne : ∀ᶠ n in atTop, wedge (u n) q.1 q.2 hqi ≠ 0 :=
      hconv.eventually (isOpen_ne.mem_nhds hindex)
    have htail : SeparatedOn x T := fun r hr => hsep r (Finset.mem_insert_of_mem hr)
    filter_upwards [ih htail,hne] with n hn hnew
    intro r hr
    rcases Finset.mem_insert.mp hr with heq | hr'
    · subst r
      exact ⟨hqdist, hqi, hnew⟩
    · exact hn r hr'

theorem rotateMass_positive_eventually {x : Point m d} {a b : Fin m}
    (hpos : ∀ k, 0 < x.1 k) :
    ∀ᶠ n in atTop, ∀ q, 0 < labelRotate a b (smallAngle n) (massCoord x) q := by
  rw [eventually_all]
  intro q
  have hcont : Continuous (fun θ : ℝ => labelRotate a b θ (massCoord x) q) := by
    unfold labelRotate
    split_ifs <;> fun_prop
  have hzero : labelRotate a b 0 (massCoord x) q = massCoord x q := by
    by_cases hqa : q = a
    · subst q
      simp [labelRotate,Real.cos_zero,Real.sin_zero]
    · by_cases hqb : q = b
      · subst q
        simp [labelRotate,Real.cos_zero,Real.sin_zero,hqa]
      · simp [labelRotate,hqa,hqb]
  have hlim : Tendsto (fun n => labelRotate a b (smallAngle n) (massCoord x) q)
      atTop (𝓝 (massCoord x q)) := by
    have hca : ContinuousAt (fun θ : ℝ => labelRotate a b θ (massCoord x) q) 0 :=
      hcont.continuousAt
    have h := hca.tendsto
    rw [hzero] at h
    exact h.comp smallAngle_tendsto
  exact hlim.eventually (Ioi_mem_nhds (massCoord_pos hpos q))

theorem rotate_zero_mass_preserve_open [NeZero d] {x : Point m d} (hx : Valid x)
    {k : Fin m} (hkzero : x.1 k = 0) (S : Finset (Fin m))
    (hprev : PositiveOn x S) (U : Set (Point m d)) (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ y : Point m d, y ∈ U ∧ Valid y ∧ PositiveOn y (insert k S) := by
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
  refine ⟨y,huU,hyvalid,?_⟩
  intro q hq
  rcases Finset.mem_insert.mp hq with heq | hq
  · simpa [heq] using hnew
  · exact huPos q hq

theorem positive_point_dense [NeZero d] {x : Point m d} (hx : Valid x)
    (U : Set (Point m d)) (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ y : Point m d, y ∈ U ∧ Valid y ∧ ∀ k, 0 < y.1 k := by
  classical
  have haux : ∀ S : Finset (Fin m), ∀ x : Point m d, Valid x → x ∈ U →
      ∃ y : Point m d, y ∈ U ∧ Valid y ∧ PositiveOn y S := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        intro x hx hxU
        exact ⟨x,hxU,hx,by simp [PositiveOn]⟩
    | @insert k S hk ih =>
        intro x hx hxU
        obtain ⟨y,hyU,hy,hpos⟩ := ih x hx hxU
        by_cases hzero : y.1 k = 0
        · obtain ⟨z,hzU,hz,hzpos⟩ :=
            rotate_zero_mass_preserve_open hy hzero S hpos U hU hyU
          exact ⟨z,hzU,hz,hzpos⟩
        · have hpk : 0 < y.1 k := lt_of_le_of_ne (hy.nonneg k) (Ne.symm hzero)
          refine ⟨y,hyU,hy,?_⟩
          intro j hj
          rcases Finset.mem_insert.mp hj with h | h
          · simpa [h] using hpk
          · exact hpos j h
  obtain ⟨y,hyU,hy,hpos⟩ := haux Finset.univ x hx hxU
  exact ⟨y,hyU,hy,fun k => hpos k (Finset.mem_univ k)⟩

theorem rotate_colliding_pair_preserve_open [NeZero d] {x : Point m d}
    (hx : Valid x) (hpos : ∀ q, 0 < x.1 q)
    {k l : Fin m} (hkl : k ≠ l)
    (hcollision : ∀ i, wedge x k l i = 0)
    (hthird : ∃ j, j ≠ k ∧ j ≠ l ∧ ∃ i, wedge x k j i ≠ 0)
    (T : Finset (Fin m × Fin m)) (hprev : SeparatedOn x T)
    (U : Set (Point m d)) (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ y : Point m d, y ∈ U ∧ Valid y ∧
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
  refine ⟨u n,hyU,hyvalid,?_,?_⟩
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

theorem exists_third_for_colliding_pair [NeZero d] {x : Point m d}
    (hx : Valid x) (hpos : ∀ q, 0 < x.1 q) {k l : Fin m}
    (hcollision : ∀ i, wedge x k l i = 0) :
    ∃ j, j ≠ k ∧ j ≠ l ∧ ∃ i, wedge x k j i ≠ 0 := by
  classical
  by_contra hn
  push Not at hn
  have hvk : 0 < massCoord x k := massCoord_pos hpos k
  have hnorm : labelDot (massCoord x) (massCoord x) = 1 := by
    unfold labelDot massCoord
    calc
      (∑ q, Real.sqrt (x.1 q) * Real.sqrt (x.1 q)) = ∑ q, x.1 q := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [Real.mul_self_sqrt (hx.nonneg q)]
      _ = 1 := hx.total
  have hcenter (i : Fin d) :
      labelDot (massCoord x) (rowCoord x i) = 0 := by
    unfold labelDot massCoord rowCoord
    simpa [mul_comm] using hx.centered i
  have hratio (i : Fin d) (q : Fin m) :
      x.2 q i = massCoord x q * x.2 k i / massCoord x k := by
    by_cases hq : q = k
    · subst q
      field_simp [ne_of_gt hvk]
    · have hz : wedge x k q i = 0 := by
        by_cases hql : q = l
        · subst q
          exact hcollision i
        · exact hn q hq hql i
      have hmul : massCoord x k * x.2 q i = massCoord x q * x.2 k i := by
        unfold wedge at hz
        linarith
      field_simp [ne_of_gt hvk]
      nlinarith [hmul]
  have hyzero (i : Fin d) (q : Fin m) : x.2 q i = 0 := by
    have hsumEq :
        (∑ r, massCoord x r * x.2 r i) =
          (∑ r, massCoord x r * (massCoord x r * x.2 k i / massCoord x k)) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [hratio i r]
    have hfactor :
        (∑ r, massCoord x r * (massCoord x r * x.2 k i / massCoord x k)) =
          labelDot (massCoord x) (massCoord x) * (x.2 k i / massCoord x k) := by
      calc
        _ = ∑ r, (massCoord x r * massCoord x r) *
            (x.2 k i / massCoord x k) := by
              apply Finset.sum_congr rfl
              intro r hr
              ring
        _ = (∑ r, massCoord x r * massCoord x r) *
            (x.2 k i / massCoord x k) := by rw [Finset.sum_mul]
        _ = _ := by rfl
    have hyk : x.2 k i = 0 := by
      have hc : (∑ r, massCoord x r * x.2 r i) = 0 := by
        simpa [labelDot,rowCoord] using hcenter i
      rw [hsumEq,hfactor,hnorm] at hc
      field_simp [ne_of_gt hvk] at hc
      simpa using hc
    rw [hratio i q,hyk]
    simp
  have htraceZero : (∑ i, temp x i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    unfold temp cov
    apply Finset.sum_eq_zero
    intro q hq
    simp [hyzero i q]
  rw [hx.trace] at htraceZero
  have hdpos : (0:ℝ) < (d:ℝ) := by
    have hdne : d ≠ 0 := NeZero.ne d
    exact_mod_cast (Nat.pos_of_ne_zero hdne)
  linarith

theorem separated_point_dense [NeZero d] {x : Point m d} (hx : Valid x)
    (hpos : ∀ q, 0 < x.1 q) (U : Set (Point m d)) (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ y : Point m d, y ∈ U ∧ Valid y ∧
      (∀ q, 0 < y.1 q) ∧ Separated y := by
  classical
  let pairs : Finset (Fin m × Fin m) := Finset.univ.filter fun q => q.1 ≠ q.2
  have haux : ∀ T : Finset (Fin m × Fin m),
      (∀ r ∈ T, r.1 ≠ r.2) → ∀ x : Point m d, Valid x →
      (∀ q, 0 < x.1 q) → x ∈ U →
      ∃ y : Point m d, y ∈ U ∧ Valid y ∧ (∀ q, 0 < y.1 q) ∧ SeparatedOn y T := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        intro hT x hx hpos hxU
        exact ⟨x,hxU,hx,hpos,by simp [SeparatedOn]⟩
    | @insert q T hq ih =>
        intro hT x hx hpos hxU
        have hqdist : q.1 ≠ q.2 := hT q (Finset.mem_insert_self q T)
        have hTold : ∀ r ∈ T, r.1 ≠ r.2 := by
          intro r hr
          exact hT r (Finset.mem_insert_of_mem hr)
        obtain ⟨y,hyU,hy,hypos,hprior⟩ := ih hTold x hx hpos hxU
        by_cases hqgood : ∃ i, wedge y q.1 q.2 i ≠ 0
        · obtain ⟨i,hi⟩ := hqgood
          refine ⟨y,hyU,hy,hypos,?_⟩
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
          obtain ⟨z,hzU,hz,hzpos,hzsep⟩ :=
            rotate_colliding_pair_preserve_open hy hypos
              hqdist hcollision
              ⟨j,hjk,hjl,i,hi⟩ T hprior U hU hyU
          exact ⟨z,hzU,hz,hzpos,hzsep⟩
  have hpairs : ∀ r ∈ pairs, r.1 ≠ r.2 := by
    intro r hr
    exact (Finset.mem_filter.mp hr).2
  obtain ⟨y,hyU,hy,hypos,hysep⟩ := haux pairs hpairs x hx hpos hxU
  refine ⟨y,hyU,hy,hypos,?_⟩
  intro k l hkl
  have hmem : (k,l) ∈ pairs := by
    simp [pairs,hkl]
  exact (hysep (k,l) hmem).2

theorem approachable_of_valid [NeZero d] {x : Point m d} (hx : Valid x) :
    Approachable x := by
  classical
  let S : Set (Point m d) := {y | ∃ A : Cloud (Fin m) d, Standard A.start ∧ code A = y}
  have hclosure : x ∈ closure S := by
    rw [mem_closure_iff]
    intro U hU hxU
    obtain ⟨y,hyU,hy,hyp⟩ := positive_point_dense hx U hU hxU
    obtain ⟨z,hzU,hz,hzp,hzs⟩ := separated_point_dense hy hyp U hU hyU
    let A : Cloud (Fin m) d := cloudOfPoint z hz hzp hzs
    have hstd : Standard A.start := by
      simpa [A] using cloudOfPoint_standard hz hzp hzs
    have hcode : code A = z := by
      simpa [A] using code_cloudOfPoint hz hzp hzs
    exact ⟨z, ⟨hzU, ⟨A,hstd,hcode⟩⟩⟩
  have hmetric : ∀ ε > (0:ℝ), ∃ y ∈ S, dist x y < ε :=
    Metric.mem_closure_iff.mp hclosure
  let r : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1)
  have hrpos (n : ℕ) : 0 < r n := by positivity
  choose y hyS hydist using fun n => hmetric (r n) (hrpos n)
  have hyconv : Tendsto y atTop (𝓝 x) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hrconv : Tendsto r atTop (𝓝 0) := by
      unfold r
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have hevent : ∀ᶠ n in atTop, r n < ε := hrconv.eventually (Iio_mem_nhds hε)
    filter_upwards [hevent] with n hn
    rw [dist_comm]
    exact (hydist n).trans hn
  choose A hA hcode using hyS
  refine ⟨A,hA,?_⟩
  simpa only [hcode] using hyconv

end Peak

end
end Landau.Sharp
