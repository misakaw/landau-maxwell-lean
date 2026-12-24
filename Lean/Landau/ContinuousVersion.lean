module

public import Mathlib.Probability.Process.Kolmogorov
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

@[expose] public section

/-! A dyadic Borel--Cantelli estimate for fourth-moment processes. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable (X : ℝ → Ω → ℝ) {C : ℝ}

def gridTime (n k : ℕ) : ℝ := (k : ℝ) / (2:ℝ)^n

def badEdge (n k : ℕ) : Set Ω :=
  {ω | (9/10:ℝ)^n < |X (gridTime (n) (k+1)) ω - X (gridTime n k) ω|}

def badLevel (N n : ℕ) : Set Ω :=
  ⋃ k ∈ Finset.range (N * 2^n), badEdge X n k

def sampleTime (n : ℕ) (t : ℝ) : ℝ :=
  gridTime n ⌊(2:ℝ)^n * t⌋₊

def goodPaths (X : ℝ → Ω → ℝ) : Set Ω :=
  ⋂ N : ℕ, ⋃ m : ℕ, ⋂ n ∈ Ici m, (badLevel X N n)ᶜ

omit [MeasurableSpace Ω] in
lemma mem_goodPaths_iff (ω : Ω) :
    ω ∈ goodPaths X ↔ ∀ N : ℕ, ∀ᶠ n : ℕ in atTop, ω ∉ badLevel X N n := by
  simp [goodPaths, Filter.eventually_atTop]

lemma measurableSet_badEdge (hm : ∀ t, Measurable (X t)) (n k : ℕ) :
    MeasurableSet (badEdge X n k) := by
  have hval : Measurable (fun ω =>
      |X (gridTime n (k+1)) ω - X (gridTime n k) ω|) :=
    _root_.continuous_abs.measurable.comp ((hm _).sub (hm _))
  exact measurableSet_lt measurable_const hval

lemma measurableSet_badLevel (hm : ∀ t, Measurable (X t)) (N n : ℕ) :
    MeasurableSet (badLevel X N n) := by
  unfold badLevel
  apply MeasurableSet.iUnion
  intro k
  apply MeasurableSet.iUnion
  intro hk
  exact measurableSet_badEdge (X := X) hm n k

lemma measurableSet_goodPaths (hm : ∀ t, Measurable (X t)) :
    MeasurableSet (goodPaths X) := by
  unfold goodPaths
  apply MeasurableSet.iInter
  intro N
  apply MeasurableSet.iUnion
  intro m
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iInter
  intro hn
  exact (measurableSet_badLevel (X := X) hm N n).compl


lemma sampleTime_bounds {n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    sampleTime n t ≤ t ∧ t < sampleTime n t + 1 / (2:ℝ)^n := by
  have hden : 0 < (2:ℝ)^n := by positivity
  have hfloor : (⌊(2:ℝ)^n * t⌋₊ : ℝ) ≤ (2:ℝ)^n * t :=
    Nat.floor_le (by positivity)
  have hfloor' : (2:ℝ)^n * t < (⌊(2:ℝ)^n * t⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  constructor
  · unfold sampleTime gridTime
    apply (div_le_iff₀ hden).2
    simpa only [mul_comm] using hfloor
  · have hsum :
        gridTime n ⌊(2:ℝ)^n * t⌋₊ + 1 / (2:ℝ)^n =
          ((⌊(2:ℝ)^n * t⌋₊ : ℝ) + 1) / (2:ℝ)^n := by
      unfold gridTime
      field_simp
      
    change t < gridTime n ⌊(2:ℝ)^n * t⌋₊ + 1 / (2:ℝ)^n
    rw [hsum]
    apply (lt_div_iff₀ hden).2
    nlinarith

lemma gridTime_succ_even (n k : ℕ) : gridTime n k = gridTime (n+1) (2*k) := by
  unfold gridTime
  rw [pow_succ]
  push_cast
  field_simp

lemma sampleTime_succ_indices {n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    let k := ⌊(2:ℝ)^n * t⌋₊
    let l := ⌊(2:ℝ)^(n+1) * t⌋₊
    2*k ≤ l ∧ l ≤ 2*k+1 := by
  dsimp only
  have hfloor : (⌊(2:ℝ)^n * t⌋₊ : ℝ) ≤ (2:ℝ)^n * t :=
    Nat.floor_le (by positivity)
  have hfloor' : (2:ℝ)^n * t < (⌊(2:ℝ)^n * t⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hlow : ((2 * ⌊(2:ℝ)^n * t⌋₊ : ℕ) : ℝ) ≤ (2:ℝ)^(n+1) * t := by
    rw [pow_succ]
    push_cast
    nlinarith
  have hhigh : (2:ℝ)^(n+1) * t <
      ((2 * ⌊(2:ℝ)^n * t⌋₊ + 2 : ℕ) : ℝ) := by
    rw [pow_succ]
    push_cast
    nlinarith
  have hlowNat : 2 * ⌊(2:ℝ)^n * t⌋₊ ≤ ⌊(2:ℝ)^(n+1) * t⌋₊ :=
    Nat.le_floor hlow
  have hhighNat : ⌊(2:ℝ)^(n+1) * t⌋₊ <
      2 * ⌊(2:ℝ)^n * t⌋₊ + 2 :=
    (Nat.floor_lt (by positivity)).2 hhigh
  omega

lemma sampleTime_index_le {N n : ℕ} {t : ℝ} (ht : 0 ≤ t) (htN : t ≤ N) :
    ⌊(2:ℝ)^n * t⌋₊ ≤ N * 2^n := by
  have hq := (sampleTime_bounds (n := n) ht).1.trans htN
  unfold sampleTime gridTime at hq
  have hreal : (⌊(2:ℝ)^n * t⌋₊ : ℝ) ≤ (N:ℝ) * (2:ℝ)^n :=
    (div_le_iff₀ (by positivity : 0 < (2:ℝ)^n)).1 hq
  exact_mod_cast hreal

lemma sampleTime_index_close {n : ℕ} {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hclose : |s-t| ≤ 1/(2:ℝ)^n) :
    let k := ⌊(2:ℝ)^n * s⌋₊
    let l := ⌊(2:ℝ)^n * t⌋₊
    k ≤ l+1 ∧ l ≤ k+1 := by
  dsimp only
  have hden : 0 < (2:ℝ)^n := by positivity
  have hsk : (⌊(2:ℝ)^n * s⌋₊ : ℝ) ≤ (2:ℝ)^n * s := Nat.floor_le (by positivity)
  have hsl : (2:ℝ)^n * s < (⌊(2:ℝ)^n * s⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have htk : (⌊(2:ℝ)^n * t⌋₊ : ℝ) ≤ (2:ℝ)^n * t := Nat.floor_le (by positivity)
  have htl : (2:ℝ)^n * t < (⌊(2:ℝ)^n * t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hab : -(1/(2:ℝ)^n) ≤ s-t ∧ s-t ≤ 1/(2:ℝ)^n := abs_le.mp hclose
  have hst : (2:ℝ)^n * s ≤ (2:ℝ)^n * t + 1 := by
    have hmul := mul_le_mul_of_nonneg_right hab.2 (le_of_lt hden)
    field_simp at hmul
    nlinarith
  have hts : (2:ℝ)^n * t ≤ (2:ℝ)^n * s + 1 := by
    have hmul := mul_le_mul_of_nonneg_right hab.1 (le_of_lt hden)
    field_simp at hmul
    nlinarith
  constructor
  · have hlt : (2:ℝ)^n * s < ((⌊(2:ℝ)^n * t⌋₊ + 2 : ℕ) : ℝ) := by
      push_cast
      nlinarith
    have hfloor : ⌊(2:ℝ)^n * s⌋₊ < ⌊(2:ℝ)^n * t⌋₊ + 2 :=
      (Nat.floor_lt (by positivity)).2 hlt
    omega
  · have hlt : (2:ℝ)^n * t < ((⌊(2:ℝ)^n * s⌋₊ + 2 : ℕ) : ℝ) := by
      push_cast
      nlinarith
    have hfloor : ⌊(2:ℝ)^n * t⌋₊ < ⌊(2:ℝ)^n * s⌋₊ + 2 :=
      (Nat.floor_lt (by positivity)).2 hlt
    omega

omit [MeasurableSpace Ω] in
lemma good_not_badEdge {N n k : ℕ} {ω : Ω}
    (hgood : ω ∉ badLevel X N n) (hk : k < N * 2^n) :
    ω ∉ badEdge X n k := by
  intro he
  apply hgood
  simp only [badLevel, Set.mem_iUnion]
  exact ⟨k, ⟨Finset.mem_range.mpr hk, he⟩⟩

omit [MeasurableSpace Ω] in
lemma sample_values_close {N n : ℕ} {s t : ℝ} {ω : Ω}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hsN : s ≤ N) (htN : t ≤ N)
    (hclose : |s-t| ≤ 1/(2:ℝ)^n) (hgood : ω ∉ badLevel X N n) :
    |X (sampleTime n t) ω - X (sampleTime n s) ω| ≤ (9/10:ℝ)^n := by
  let k : ℕ := ⌊(2:ℝ)^n * s⌋₊
  let l : ℕ := ⌊(2:ℝ)^n * t⌋₊
  have hkl := sampleTime_index_close (n := n) hs ht hclose
  have hidx : k = l ∨ l = k+1 ∨ k = l+1 := by dsimp [k, l] at hkl ⊢; omega
  have hsk : sampleTime n s = gridTime n k := by rfl
  have htl : sampleTime n t = gridTime n l := by rfl
  rcases hidx with heq | hforward | hbackward
  · rw [htl, hsk, heq]
    simp
    positivity
  · have hlbound : l ≤ N * 2^n := sampleTime_index_le ht htN
    have hkRange : k < N * 2^n := by omega
    have hnot := good_not_badEdge (X := X) hgood hkRange
    rw [htl, hsk, hforward]
    change ¬ ((9/10:ℝ)^n <
      |X (gridTime n (k+1)) ω - X (gridTime n k) ω|) at hnot
    exact le_of_not_gt hnot
  · have hkbound : k ≤ N * 2^n := sampleTime_index_le hs hsN
    have hlRange : l < N * 2^n := by omega
    have hnot := good_not_badEdge (X := X) hgood hlRange
    rw [htl, hsk, hbackward]
    have hineq : ¬ ((9/10:ℝ)^n <
        |X (gridTime n (l+1)) ω - X (gridTime n l) ω|) := hnot
    have hineq' : |X (gridTime n l) ω - X (gridTime n (l+1)) ω| ≤ (9/10:ℝ)^n := by
      simpa [abs_sub_comm] using le_of_not_gt hineq
    simpa [abs_sub_comm] using hineq'

omit [MeasurableSpace Ω] in
lemma sample_increment_bound {N n : ℕ} {t : ℝ} {ω : Ω}
    (ht : 0 ≤ t) (htN : t ≤ N) (hgood : ω ∉ badLevel X N (n+1)) :
    |X (sampleTime (n+1) t) ω - X (sampleTime n t) ω| ≤ (9/10:ℝ)^(n+1) := by
  let k : ℕ := ⌊(2:ℝ)^n * t⌋₊
  let l : ℕ := ⌊(2:ℝ)^(n+1) * t⌋₊
  have hkl := sampleTime_succ_indices (n := n) ht
  have hidx : l = 2*k ∨ l = 2*k+1 := by dsimp [k, l] at hkl ⊢; omega
  have hq : sampleTime n t = gridTime n k := by rfl
  have hq' : sampleTime (n+1) t = gridTime (n+1) l := by rfl
  rcases sampleTime_bounds (n := n+1) ht with ⟨hqle, _⟩
  have hlreal : (l:ℝ) ≤ (N:ℝ) * (2:ℝ)^(n+1) := by
    have hqN : sampleTime (n+1) t ≤ N := hqle.trans htN
    rw [hq'] at hqN
    unfold gridTime at hqN
    exact (div_le_iff₀ (by positivity : 0 < (2:ℝ)^(n+1))).1 hqN
  have hlNat : l ≤ N * 2^(n+1) := by exact_mod_cast hlreal
  rcases hidx with hidx | hidx
  · rw [hq', hq, hidx, gridTime_succ_even n k]
    simp
    positivity
  · have hkRange : 2*k ∈ Finset.range (N * 2^(n+1)) := by
      rw [Finset.mem_range]
      omega
    have hnotedge : ω ∉ badEdge X (n+1) (2*k) := by
      intro he
      apply hgood
      simp only [badLevel, Set.mem_iUnion]
      exact ⟨2*k, ⟨hkRange, he⟩⟩
    rw [hq', hq, hidx, gridTime_succ_even n k]
    change ¬ ((9/10:ℝ)^(n+1) <
      |X (gridTime (n+1) (2*k+1)) ω - X (gridTime (n+1) (2*k)) ω|) at hnotedge
    exact le_of_not_gt hnotedge

omit [MeasurableSpace Ω] in
lemma goodPath_sample_cauchy {t : ℝ} {ω : Ω} (ht : 0 ≤ t)
    (hω : ω ∈ goodPaths X) : CauchySeq (fun n => X (sampleTime n t) ω) := by
  let N : ℕ := ⌈t⌉₊
  have htN : t ≤ (N:ℝ) := by exact Nat.le_ceil t
  have hEventual : ∀ᶠ n : ℕ in atTop, ω ∉ badLevel X N n :=
    (mem_goodPaths_iff (X := X) ω).1 hω N
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 hEventual
  let u : ℕ → ℝ := fun n => X (sampleTime (n₀+n) t) ω
  let d : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal ((9/10:ℝ)^(n₀+n+1))
  have hgeom : Summable (fun n : ℕ => (9/10:ℝ)^n) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have htail : Summable (fun n : ℕ => (9/10:ℝ)^(n₀+n+1)) := by
    have hshift : ∀ n, (9/10:ℝ)^(n₀+n+1) =
        (9/10:ℝ)^(n₀+1) * (9/10:ℝ)^n := by
      intro n
      rw [show n₀+n+1 = (n₀+1)+n by omega, pow_add]
    simpa only [hshift] using hgeom.mul_left ((9/10:ℝ)^(n₀+1))
  have hfinite : ∑' n : ℕ, d n ≠ ∞ := by
    unfold d
    exact htail.tsum_ofReal_ne_top
  have hinc : ∀ n, edist (u n) (u n.succ) ≤ d n := by
    intro n
    have hbad : ω ∉ badLevel X N (n₀+n+1) := by
      apply hn₀
      omega
    have hstep := sample_increment_bound (X := X) ht htN hbad
    change edist (X (sampleTime (n₀+n) t) ω)
      (X (sampleTime (n₀+n+1) t) ω) ≤ _
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (by simpa [d, abs_sub_comm] using hstep)
  have hu : CauchySeq u := cauchySeq_of_edist_le_of_tsum_ne_top d hinc hfinite
  rw [cauchySeq_iff] at hu ⊢
  intro V hV
  obtain ⟨m, hm⟩ := hu V hV
  refine ⟨n₀+m, ?_⟩
  intro k hk l hl
  have hk' : m ≤ k-n₀ := by omega
  have hl' : m ≤ l-n₀ := by omega
  have hp := hm (k-n₀) hk' (l-n₀) hl'
  simpa [u, Nat.add_sub_of_le (by omega : n₀ ≤ k),
    Nat.add_sub_of_le (by omega : n₀ ≤ l)] using hp

noncomputable def modifiedSample (X : ℝ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) : ℝ := by
  classical
  exact if t < 0 then 0 else if ω ∈ goodPaths X then X (sampleTime n t) ω else 0

noncomputable def continuousVersion (X : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  limUnder atTop (fun n => modifiedSample (X := X) n t ω)

omit [MeasurableSpace Ω] in
lemma modifiedSample_tendsto {t : ℝ} {ω : Ω} :
    Tendsto (fun n => modifiedSample (X := X) n t ω) atTop
      (𝓝 (continuousVersion (X := X) t ω)) := by
  classical
  by_cases htneg : t < 0
  · have hconst : (fun n => modifiedSample (X := X) n t ω) = fun _ => (0:ℝ) := by
      funext n
      simp [modifiedSample, htneg]
    rw [hconst]
    have hlim : limUnder atTop (fun _ : ℕ => (0:ℝ)) = 0 :=
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0)).limUnder_eq
    change Tendsto (fun _ : ℕ => (0:ℝ)) atTop
      (𝓝 (limUnder atTop (fun n => modifiedSample (X := X) n t ω)))
    rw [hconst, hlim]
    exact tendsto_const_nhds
  · have ht : 0 ≤ t := le_of_not_gt htneg
    by_cases hw : ω ∈ goodPaths X
    · have hc := goodPath_sample_cauchy (X := X) ht hw
      have htend : Tendsto (fun n => X (sampleTime n t) ω) atTop
          (𝓝 (limUnder atTop (fun n => X (sampleTime n t) ω))) := hc.tendsto_limUnder
      simpa [modifiedSample, htneg, hw, continuousVersion] using htend
    · have hconst : (fun n => modifiedSample (X := X) n t ω) = fun _ => (0:ℝ) := by
        funext n
        simp [modifiedSample, htneg, hw]
      rw [hconst]
      have hlim : limUnder atTop (fun _ : ℕ => (0:ℝ)) = 0 :=
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0)).limUnder_eq
      change Tendsto (fun _ : ℕ => (0:ℝ)) atTop
        (𝓝 (limUnder atTop (fun n => modifiedSample (X := X) n t ω)))
      rw [hconst, hlim]
      exact tendsto_const_nhds

lemma measurable_continuousVersion (hm : ∀ t, Measurable (X t)) (t : ℝ) :
    Measurable (continuousVersion (X := X) t) := by
  classical
  apply measurable_of_tendsto_metrizable
    (f := fun n ω => modifiedSample (X := X) n t ω)
  · intro n
    unfold modifiedSample
    by_cases htneg : t < 0
    · simp [htneg]
    · simp only [ite_eq_right htneg]
      exact Measurable.ite (measurableSet_goodPaths (X := X) hm)
        (hm (sampleTime n t)) measurable_const
  · rw [tendsto_pi_nhds]
    intro ω
    exact modifiedSample_tendsto (X := X) (ω := ω)

omit [MeasurableSpace Ω] in
lemma geometric_tail_eq (m : ℕ) :
    (∑' n : ℕ, (9/10:ℝ)^(m+n+1)) = 10 * (9/10:ℝ)^(m+1) := by
  have hgeom : Summable (fun n : ℕ => (9/10:ℝ)^n) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hpow : ∀ n, (9/10:ℝ)^(m+n+1) =
      (9/10:ℝ)^(m+1) * (9/10:ℝ)^n := by
    intro n
    rw [show m+n+1 = (m+1)+n by omega, pow_add]
  calc
    _ = (9/10:ℝ)^(m+1) * ∑' n : ℕ, (9/10:ℝ)^n := by
      rw [show (fun n : ℕ => (9/10:ℝ)^(m+n+1)) =
        fun n => (9/10:ℝ)^(m+1) * (9/10:ℝ)^n by funext n; exact hpow n]
      exact hgeom.tsum_mul_left _
    _ = 10 * (9/10:ℝ)^(m+1) := by
      have h := hgeom.tsum_pow_mul_one_sub
      norm_num at h
      have hsum : (∑' n : ℕ, (9/10:ℝ)^n) = 10 := by linarith
      rw [hsum]
      ring

omit [MeasurableSpace Ω] in
lemma sample_limit_tail_bound {N m : ℕ} {t : ℝ} {ω : Ω}
    (ht : 0 ≤ t) (htN : t ≤ N) (hω : ω ∈ goodPaths X)
    (hbad : ∀ n ≥ m, ω ∉ badLevel X N (n+1)) :
    dist (continuousVersion X t ω) (X (sampleTime m t) ω) ≤
      10 * (9/10:ℝ)^(m+1) := by
  let f : ℕ → ℝ := fun n => X (sampleTime (n+m) t) ω
  let d : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal ((9/10:ℝ)^(n+m+1))
  have hgeom : Summable (fun n : ℕ => (9/10:ℝ)^n) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have htail : Summable (fun n : ℕ => (9/10:ℝ)^(m+n+1)) := by
    have hpow : ∀ n, (9/10:ℝ)^(m+n+1) =
        (9/10:ℝ)^(m+1) * (9/10:ℝ)^n := by
      intro n
      rw [show m+n+1 = (m+1)+n by omega, pow_add]
    rw [show (fun n : ℕ => (9/10:ℝ)^(m+n+1) ) =
      fun n => (9/10:ℝ)^(m+1) * (9/10:ℝ)^n by funext n; exact hpow n]
    exact hgeom.mul_left _
  have htsum : ∑' n : ℕ, d n = ENNReal.ofReal (10*(9/10:ℝ)^(m+1)) := by
    have htail' : Summable (fun n : ℕ => (9/10:ℝ)^(n+m+1)) := by
      have heq : (fun n : ℕ => (9/10:ℝ)^(n+m+1)) =
          fun n => (9/10:ℝ)^(m+n+1) := by
        funext n
        congr 1
        omega
      rw [heq]
      exact htail
    have hsum : (∑' n : ℕ, (9/10:ℝ)^(n+m+1)) =
        ∑' n : ℕ, (9/10:ℝ)^(m+n+1) := by
      apply tsum_congr
      intro n
      congr 1
      omega
    calc
      ∑' n : ℕ, d n = ∑' n : ℕ, ENNReal.ofReal ((9/10:ℝ)^(n+m+1)) := by
        congr 1
      _ = ENNReal.ofReal (∑' n : ℕ, (9/10:ℝ)^(n+m+1)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) htail').symm
      _ = ENNReal.ofReal (10*(9/10:ℝ)^(m+1)) := by
        rw [hsum]
        exact congrArg ENNReal.ofReal (geometric_tail_eq m)
  have hlim : Tendsto f atTop (𝓝 (continuousVersion X t ω)) := by
    have hbase := goodPath_sample_cauchy (X := X) ht hω
    have hbase' := hbase.tendsto_limUnder
    have hlimEq : limUnder atTop (fun n => X (sampleTime n t) ω) =
        continuousVersion X t ω := by
      simp [continuousVersion, modifiedSample, not_lt_of_ge ht, hω]
    simpa [f, hlimEq, Function.comp_def] using hbase'.comp (tendsto_add_atTop_nat m)
  have hinc : ∀ n, edist (f n) (f n.succ) ≤ d n := by
    intro n
    have hb := hbad (n+m) (by omega)
    have hstep := sample_increment_bound (X := X) (n := n+m) ht htN hb
    rw [edist_dist, Real.dist_eq]
    have hstep' : |X (sampleTime (n+m) t) ω - X (sampleTime (n.succ+m) t) ω| ≤
        (9/10:ℝ)^(n+m+1) := by
      rw [show n.succ+m = n+m+1 by omega]
      simpa only [abs_sub_comm] using hstep
    exact ENNReal.ofReal_le_ofReal (by simpa only [f, d] using hstep')
  have hdistE := edist_le_tsum_of_edist_le_of_tendsto d hinc hlim 0
  have hdistE' : edist (f 0) (continuousVersion X t ω) ≤ ∑' n : ℕ, d n := by
    simpa using hdistE
  rw [htsum] at hdistE'
  have hdist : dist (f 0) (continuousVersion X t ω) ≤
      10 * (9/10:ℝ)^(m+1) :=
    (edist_le_ofReal (by positivity)).1 hdistE'
  simpa [f, dist_comm] using hdist

omit [MeasurableSpace Ω] in
theorem goodPath_continuousOn {ω : Ω} (hω : ω ∈ goodPaths X) :
    ContinuousOn (fun t => continuousVersion X t ω) (Ici (0:ℝ)) := by
  apply Metric.continuousOn_iff.2
  intro t ht ε hε
  have ht0 : 0 ≤ t := by simpa using ht
  let N : ℕ := ⌈t⌉₊ + 1
  have htN : t ≤ (N:ℝ) := by
    have hceil : t ≤ (⌈t⌉₊:ℝ) := Nat.le_ceil t
    have hN_eq : (N:ℝ) = (⌈t⌉₊:ℝ) + 1 := by simp [N]
    rw [hN_eq]
    linarith
  have heventual : ∀ᶠ n : ℕ in atTop, ω ∉ badLevel X N n :=
    (mem_goodPaths_iff (X := X) ω).1 hω N
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 heventual
  have hpow : Tendsto (fun n : ℕ => (9/10:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (r := (9/10:ℝ)) (by positivity) (by norm_num)
  have hp : Tendsto (fun n : ℕ => 19*(9/10:ℝ)^n) atTop (𝓝 0) := by
    simpa using hpow.const_mul 19
  have hsmall : ∀ᶠ n : ℕ in atTop, 19*(9/10:ℝ)^n < ε :=
    hp.eventually (Iio_mem_nhds hε)
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.1 hsmall
  let m : ℕ := max n₀ n₁
  have hm₀ : n₀ ≤ m := le_max_left _ _
  have hm₁ : n₁ ≤ m := le_max_right _ _
  have hsmallm : 19*(9/10:ℝ)^m < ε := hn₁ m hm₁
  let δ : ℝ := min 1 (1/(2:ℝ)^m)
  refine ⟨δ, lt_min (by norm_num) (by positivity), ?_⟩
  intro s hs hdist
  have hs0 : 0 ≤ s := by simpa using hs
  have hdist1 : |s-t| < 1 := by
    have := hdist.trans_le (min_le_left _ _)
    simpa [Real.dist_eq] using this
  have hclose : |s-t| ≤ 1/(2:ℝ)^m := by
    have := hdist.trans_le (min_le_right _ _)
    exact le_of_lt (by simpa [Real.dist_eq] using this)
  have hsN : s ≤ (N:ℝ) := by
    have hst : s < t+1 := by linarith [(abs_lt.mp hdist1).2]
    have hceil : t ≤ (⌈t⌉₊:ℝ) := Nat.le_ceil t
    have hN_eq : (N:ℝ) = (⌈t⌉₊:ℝ) + 1 := by simp [N]
    rw [hN_eq]
    linarith
  have hgoodm : ω ∉ badLevel X N m := hn₀ m hm₀
  have hvalid : ∀ n ≥ m, ω ∉ badLevel X N (n+1) := by
    intro n hn
    exact hn₀ (n+1) (by omega)
  have htailT := sample_limit_tail_bound (X := X) ht0 htN hω hvalid
  have htailS := sample_limit_tail_bound (X := X) hs0 hsN hω hvalid
  have hmidAbs := sample_values_close (X := X) hs0 ht0 hsN htN hclose hgoodm
  have hmid : dist (X (sampleTime m s) ω) (X (sampleTime m t) ω) ≤ (9/10:ℝ)^m := by
    simpa [Real.dist_eq, abs_sub_comm] using hmidAbs
  have htailT' : dist (X (sampleTime m t) ω) (continuousVersion X t ω) ≤
      10*(9/10:ℝ)^(m+1) := by simpa [dist_comm] using htailT
  have htailS' : dist (continuousVersion X s ω) (X (sampleTime m s) ω) ≤
      10*(9/10:ℝ)^(m+1) := htailS
  have hpow : 10*(9/10:ℝ)^(m+1) = 9*(9/10:ℝ)^m := by
    rw [pow_succ]
    ring_nf
  have hbound : dist (continuousVersion X s ω) (continuousVersion X t ω) ≤
      19*(9/10:ℝ)^m := by
    calc
      dist (continuousVersion X s ω) (continuousVersion X t ω) ≤
          dist (continuousVersion X s ω) (X (sampleTime m s) ω) +
            dist (X (sampleTime m s) ω) (continuousVersion X t ω) := dist_triangle _ _ _
      _ ≤ 10*(9/10:ℝ)^(m+1) +
            (dist (X (sampleTime m s) ω) (X (sampleTime m t) ω) +
              dist (X (sampleTime m t) ω) (continuousVersion X t ω)) := by
          gcongr
          exact dist_triangle _ _ _
      _ ≤ 19*(9/10:ℝ)^m := by rw [hpow]; nlinarith [hmid, htailT', htailS']
  exact lt_of_le_of_lt hbound hsmallm

def endpointBad (t : ℝ) (j : ℕ) : Set Ω :=
  {ω | (1/2:ℝ)^j < |X t ω - X (sampleTime (3*j) t) ω|}

theorem endpoint_samples_converge_ae
    (hb : ∀ N : ℕ, ∃ C : ℝ, ∀ s ∈ Icc (0:ℝ) N, ∀ t ∈ Icc s N,
      Integrable (fun ω => (X t ω - X s ω)^4) P ∧
      (∫ ω, (X t ω - X s ω)^4 ∂P) ≤ C * (t-s)^2)
    {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P, Tendsto (fun j : ℕ => X (sampleTime (3*j) t) ω) atTop (𝓝 (X t ω)) := by
  let N : ℕ := ⌈t⌉₊
  have htN : t ≤ (N:ℝ) := by simpa [N] using (Nat.le_ceil t)
  obtain ⟨C, hC⟩ := hb N
  let C₀ : ℝ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  have hbound₀ : ∀ s ∈ Icc (0:ℝ) N, ∀ u ∈ Icc s N,
      Integrable (fun ω => (X u ω - X s ω)^4) P ∧
      (∫ ω, (X u ω - X s ω)^4 ∂P) ≤ C₀ * (u-s)^2 := by
    intro s hs u hu
    obtain ⟨hint, hI⟩ := hC s hs u hu
    exact ⟨hint, hI.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg _))⟩
  have hgeom : Summable (fun j : ℕ => (1/2:ℝ)^j) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hseries : Summable (fun j : ℕ => C₀ * (1/2:ℝ)^j) := hgeom.mul_left C₀
  have hseriesENN : ∑' j : ℕ, ENNReal.ofReal (C₀ * (1/2:ℝ)^j) < ∞ :=
    hseries.tsum_ofReal_lt_top
  have hprob : ∀ j : ℕ,
      P (endpointBad X t j) ≤ ENNReal.ofReal (C₀*(1/2:ℝ)^j) := by
    intro j
    let n : ℕ := 3*j
    let s : ℝ := sampleTime n t
    let ε : ℝ := (1/2:ℝ)^j
    have hs0 : 0 ≤ s := by
      dsimp [s, sampleTime, gridTime]
      positivity
    have hst : s ≤ t := (sampleTime_bounds (n := n) ht).1
    have hsN : s ≤ (N:ℝ) := hst.trans htN
    have hsi : s ∈ Icc (0:ℝ) N := ⟨hs0, hsN⟩
    have hti : t ∈ Icc s N := ⟨hst, htN⟩
    obtain ⟨hint, hI⟩ := hbound₀ s hsi t hti
    have hε : 0 < ε := by positivity
    have hstep : t-s ≤ 1/(2:ℝ)^n := by
      have := (sampleTime_bounds (n := n) ht).2
      dsimp [s] at this ⊢
      linarith
    have hratio : (t-s)^2 / ε^4 ≤ (1/2:ℝ)^j := by
      let a : ℝ := (1/2:ℝ)^j
      have ha0 : 0 ≤ a := by positivity
      have ha1 : a ≤ 1 := by
        dsimp [a]
        exact pow_le_one₀ (by norm_num) (by norm_num)
      have hleft : ((1/2:ℝ)^(3*j))^2 = a^6 := by
        dsimp [a]
        rw [show 3*j = j*3 by omega, pow_mul]
        rw [← pow_mul]
      have hq : 1/(2:ℝ)^n = (1/2:ℝ)^(3*j) := by
        simp [n]
      have hpow : ((1/2:ℝ)^(3*j))^2 ≤ ((1/2:ℝ)^j)^4 * (1/2:ℝ)^j := by
        calc
          ((1/2:ℝ)^(3*j))^2 = a^6 := hleft
          _ = a^5 * a := by ring
          _ ≤ a^5 * 1 := mul_le_mul_of_nonneg_left ha1 (by positivity)
          _ = ((1/2:ℝ)^j)^4 * (1/2:ℝ)^j := by
            dsimp [a]
            ring
      have hgap2 : (t-s)^2 ≤ ((1/2:ℝ)^(3*j))^2 := by
        have hgap0 : 0 ≤ t-s := sub_nonneg.mpr hst
        have hq0 : 0 ≤ 1/(2:ℝ)^n := by positivity
        have hprod := mul_nonneg (sub_nonneg.mpr hstep) (by linarith : 0 ≤ 1/(2:ℝ)^n + (t-s))
        calc
          (t-s)^2 ≤ (1/(2:ℝ)^n)^2 := by nlinarith [hprod]
          _ = ((1/2:ℝ)^(3*j))^2 := by rw [hq]
      apply (div_le_iff₀ (by positivity : 0 < ε^4)).2
      calc
        (t-s)^2 ≤ ((1/2:ℝ)^(3*j))^2 := hgap2
        _ ≤ (1/2:ℝ)^j * ε^4 := by
          calc
            ((1/2:ℝ)^(3*j))^2 ≤ ((1/2:ℝ)^j)^4 * (1/2:ℝ)^j := hpow
            _ = (1/2:ℝ)^j * ε^4 := by
              rw [show ε = (1/2:ℝ)^j by rfl]
              ring
    have hnonneg : 0 ≤ᵐ[P] fun ω => (X t ω - X s ω)^4 :=
      ae_of_all _ fun _ => by positivity
    have hmark := mul_meas_ge_le_integral_of_nonneg hnonneg hint (ε^4)
    have hset : P.real (endpointBad X t j) ≤
        P.real {ω | ε^4 ≤ (X t ω - X s ω)^4} := by
      apply measureReal_mono
      · intro ω hω
        change ε < |X t ω - X s ω| at hω
        change ε^4 ≤ (X t ω - X s ω)^4
        have hp : ε^4 ≤ |X t ω - X s ω|^4 := by gcongr
        calc
          ε^4 ≤ |X t ω - X s ω|^4 := hp
          _ = (X t ω - X s ω)^4 := by
            rw [pow_abs]
            exact abs_of_nonneg (by positivity)
      · exact measure_ne_top P _
    have hreal : P.real (endpointBad X t j) ≤
        (∫ ω, (X t ω - X s ω)^4 ∂P) / ε^4 := by
      apply (le_div_iff₀ (by positivity)).2
      calc
        P.real (endpointBad X t j) * ε^4 = ε^4 * P.real (endpointBad X t j) := by ring
        _ ≤ ε^4 * P.real {ω | ε^4 ≤ (X t ω - X s ω)^4} :=
          mul_le_mul_of_nonneg_left hset (by positivity)
        _ ≤ ∫ ω, (X t ω - X s ω)^4 ∂P := hmark
    have hraw : P (endpointBad X t j) ≤
        ENNReal.ofReal ((∫ ω, (X t ω - X s ω)^4 ∂P) / ε^4) := by
      rw [← ofReal_measureReal (measure_ne_top P _)]
      exact ENNReal.ofReal_le_ofReal hreal
    have hraw' : P (endpointBad X t j) ≤
        ENNReal.ofReal ((∫ ω, (X t ω - X s ω)^4 ∂P) / ε^4) := by
      simpa [endpointBad, n, s, ε] using hraw
    calc
      P (endpointBad X t j) ≤
          ENNReal.ofReal ((∫ ω, (X t ω - X s ω)^4 ∂P) / ε^4) := hraw'
      _ ≤ ENNReal.ofReal (C₀ * (1/2:ℝ)^j) := by
        apply ENNReal.ofReal_le_ofReal
        calc
          (∫ ω, (X t ω - X s ω)^4 ∂P) / ε^4 ≤ C₀*(t-s)^2 / ε^4 :=
            div_le_div_of_nonneg_right hI (by positivity)
          _ = C₀ * ((t-s)^2 / ε^4) := by ring
          _ ≤ C₀ * (1/2:ℝ)^j := mul_le_mul_of_nonneg_left hratio hC₀
  have hsum : ∑' j : ℕ, P (endpointBad X t j) ≠ ∞ := by
    exact ne_top_of_le_ne_top hseriesENN.ne (tsum_le_tsum hprob)
  have hnull : P (limsup (endpointBad X t) atTop) = 0 :=
    measure_limsup_atTop_eq_zero hsum
  have haeBad : ∀ᵐ ω ∂P, ∀ᶠ j : ℕ in atTop, ω ∉ endpointBad X t j := by
    rw [ae_iff]
    have heq : {ω | ¬ ∀ᶠ j : ℕ in atTop, ω ∉ endpointBad X t j} =
        limsup (endpointBad X t) atTop := by
      ext ω
      simp only [mem_limsup_iff_frequently_mem, Filter.Frequently, Set.mem_ofPred_eq]
    rw [heq]
    exact hnull
  have hpow : Tendsto (fun j : ℕ => (1/2:ℝ)^j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by positivity) (by norm_num)
  have hindex : Tendsto (fun j : ℕ => 3*j) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    refine Filter.eventually_atTop.2 ⟨b, ?_⟩
    intro j hj
    omega
  filter_upwards [haeBad] with ω hω
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hsmall : ∀ᶠ j : ℕ in atTop, (1/2:ℝ)^j < ε := hpow.eventually (Iio_mem_nhds hε)
  filter_upwards [hω, hsmall] with j hjBad hjSmall
  have herr : |X t ω - X (sampleTime (3*j) t) ω| ≤ (1/2:ℝ)^j :=
    le_of_not_gt (by simpa [endpointBad] using hjBad)
  simpa [Real.dist_eq, abs_sub_comm] using lt_of_le_of_lt herr hjSmall

omit [MeasurableSpace Ω] in
lemma badEdge_subset_moment {s t ε : ℝ} (hε : 0 < ε) :
    {ω | ε < |X t ω - X s ω|} ⊆ {ω | ε^4 ≤ (X t ω - X s ω)^4} := by
  intro ω hω
  change ε < |X t ω - X s ω| at hω
  change ε^4 ≤ (X t ω - X s ω)^4
  have hp : ε^4 ≤ |X t ω - X s ω|^4 := by gcongr
  calc
    ε^4 ≤ |X t ω - X s ω|^4 := hp
    _ = (X t ω - X s ω)^4 := by
      rw [pow_abs, abs_of_nonneg (show 0 ≤ (X t ω - X s ω)^4 by positivity)]

theorem badEdge_measure_le {s t ε : ℝ} (hε : 0 < ε)
    (hint : Integrable (fun ω => (X t ω - X s ω)^4) P)
    (hbound : (∫ ω, (X t ω - X s ω)^4 ∂P) ≤ C) :
    P {ω | ε < |X t ω - X s ω|} ≤ ENNReal.ofReal (C / ε^4) := by
  have hnonneg : 0 ≤ᵐ[P] fun ω => (X t ω - X s ω)^4 :=
    ae_of_all _ fun _ => by positivity
  have hmark := mul_meas_ge_le_integral_of_nonneg hnonneg hint (ε^4)
  have hsubset : P.real {ω | ε < |X t ω - X s ω|} ≤
      P.real {ω | ε^4 ≤ (X t ω - X s ω)^4} :=
    measureReal_mono (badEdge_subset_moment (X := X) hε)
  have hreal : P.real {ω | ε < |X t ω - X s ω|} ≤ C / ε^4 := by
    apply (le_div_iff₀ (by positivity)).2
    calc
      P.real {ω | ε < |X t ω - X s ω|} * ε^4 =
          ε^4 * P.real {ω | ε < |X t ω - X s ω|} := by ring
      _ ≤ ε^4 * P.real {ω | ε^4 ≤ (X t ω - X s ω)^4} :=
          mul_le_mul_of_nonneg_left hsubset (by positivity)
      _ ≤ ∫ ω, (X t ω - X s ω)^4 ∂P := hmark
      _ ≤ C := hbound
  rw [← ofReal_measureReal (measure_ne_top P _)]
  exact ENNReal.ofReal_le_ofReal hreal

lemma dyadic_adjacent_geometry {N n k : ℕ} (hk : k < N * 2^n) :
    0 ≤ gridTime n k ∧ gridTime n k ≤ gridTime n (k+1) ∧
      gridTime n (k+1) ≤ N ∧
      gridTime n (k+1) - gridTime n k = 1 / (2:ℝ)^n := by
  have hden : 0 < (2:ℝ)^n := by positivity
  have hstep : gridTime n k ≤ gridTime n (k+1) := by
    unfold gridTime
    gcongr
    exact_mod_cast Nat.le_succ k
  have hright : gridTime n (k+1) ≤ N := by
    have hk' : k + 1 ≤ N * 2^n := Nat.succ_le_iff.mpr hk
    have hk'' : ((k + 1 : ℕ) : ℝ) ≤ ((N * 2^n : ℕ) : ℝ) := by exact_mod_cast hk'
    unfold gridTime
    apply (div_le_iff₀ hden).2
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hk''
  refine ⟨?_, hstep, hright, ?_⟩
  · unfold gridTime
    positivity
  · unfold gridTime
    field_simp
    norm_num [Nat.cast_add]

lemma dyadic_step_square (n : ℕ) :
    (1 / (2:ℝ)^n)^2 = (1/4:ℝ)^n := by
  norm_num [div_pow, ← pow_mul, Nat.mul_comm]
  calc
    (2:ℝ)^(n*2) = (2^2)^n := by
      rw [Nat.mul_comm n 2, pow_mul]
    _ = 4^n := by norm_num

theorem dyadic_edge_measure_le {N n k : ℕ} (hk : k < N * 2^n) (hC : 0 ≤ C)
    (hint : Integrable (fun ω =>
      (X (gridTime n (k+1)) ω - X (gridTime n k) ω)^4) P)
    (hbound : (∫ ω,
      (X (gridTime n (k+1)) ω - X (gridTime n k) ω)^4 ∂P) ≤
      C * (gridTime n (k+1) - gridTime n k)^2) :
    P.real (badEdge X n k) ≤ C * (5/12:ℝ)^n := by
  obtain ⟨hs, hst, ht, hgap⟩ := dyadic_adjacent_geometry hk
  have heps : 0 < (9/10:ℝ)^n := by positivity
  have heps4 : (3/5:ℝ)^n ≤ ((9/10:ℝ)^n)^4 := by
    calc
      (3/5:ℝ)^n ≤ ((9/10:ℝ)^4)^n := by gcongr; norm_num
      _ = ((9/10:ℝ)^n)^4 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 4 n]
  have hscale : (1/4:ℝ)^n ≤ (5/12:ℝ)^n * ((9/10:ℝ)^n)^4 := by
    calc
      (1/4:ℝ)^n = ((5/12:ℝ) * (3/5:ℝ))^n := by congr 1; norm_num
      _ = (5/12:ℝ)^n * (3/5:ℝ)^n := by rw [mul_pow]
      _ ≤ (5/12:ℝ)^n * ((9/10:ℝ)^n)^4 :=
        mul_le_mul_of_nonneg_left heps4 (by positivity)
  have hratio : (gridTime n (k+1) - gridTime n k)^2 /
      ((9/10:ℝ)^n)^4 ≤ (5/12:ℝ)^n := by
    rw [hgap, dyadic_step_square]
    apply (div_le_iff₀ (by positivity)).2
    exact hscale
  have hraw := badEdge_measure_le (X := X)
    (s := gridTime n k) (t := gridTime n (k+1)) heps
    (C := ∫ ω, (X (gridTime n (k+1)) ω - X (gridTime n k) ω)^4 ∂P)
    hint le_rfl
  have hrawReal : P.real (badEdge X n k) ≤
      (∫ ω, (X (gridTime n (k+1)) ω - X (gridTime n k) ω)^4 ∂P) /
        ((9/10:ℝ)^n)^4 := by
    have hCint : 0 ≤ ∫ ω,
        (X (gridTime n (k+1)) ω - X (gridTime n k) ω)^4 ∂P := by
      exact integral_nonneg_of_ae (ae_of_all _ fun ω => by positivity)
    have htop : ENNReal.ofReal
        ((∫ ω, (X (gridTime n (k+1)) ω - X (gridTime n k) ω)^4 ∂P) /
          ((9/10:ℝ)^n)^4) ≠ ∞ := ENNReal.ofReal_ne_top
    calc
      P.real (badEdge X n k) = (P (badEdge X n k)).toReal := rfl
      _ ≤ (ENNReal.ofReal
        ((∫ ω, (X (gridTime n (k+1)) ω - X (gridTime n k) ω)^4 ∂P) /
          ((9/10:ℝ)^n)^4)).toReal := ENNReal.toReal_mono htop hraw
      _ = _ := by rw [ENNReal.toReal_ofReal (by positivity)]
  calc
    P.real (badEdge X n k) ≤
        (∫ ω, (X (gridTime n (k+1)) ω - X (gridTime n k) ω)^4 ∂P) /
          ((9/10:ℝ)^n)^4 := hrawReal
    _ ≤ (C * (gridTime n (k+1) - gridTime n k)^2) /
          ((9/10:ℝ)^n)^4 := div_le_div_of_nonneg_right hbound (by positivity)
    _ = C * ((gridTime n (k+1) - gridTime n k)^2 /
          ((9/10:ℝ)^n)^4) := by ring
    _ ≤ C * (5/12:ℝ)^n := mul_le_mul_of_nonneg_left hratio hC

theorem badLevel_measure_le {N n : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ s ∈ Icc (0:ℝ) N, ∀ t ∈ Icc s N,
      Integrable (fun ω => (X t ω - X s ω)^4) P ∧
      (∫ ω, (X t ω - X s ω)^4 ∂P) ≤ C * (t-s)^2) :
    P.real (badLevel X N n) ≤ (N:ℝ) * C * (5/6:ℝ)^n := by
  calc
    P.real (badLevel X N n) ≤
        ∑ k ∈ Finset.range (N * 2^n), P.real (badEdge X n k) := by
      simpa [badLevel] using (measureReal_biUnion_finset_le
        (μ := P) (Finset.range (N * 2^n)) (fun k => badEdge X n k))
    _ ≤ ∑ k ∈ Finset.range (N * 2^n), C * (5/12:ℝ)^n := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hs, hst, ht, _⟩ := dyadic_adjacent_geometry (Finset.mem_range.mp hk)
      have hsi : gridTime n k ∈ Icc (0:ℝ) N := ⟨hs, hst.trans ht⟩
      have hti : gridTime n (k+1) ∈ Icc (gridTime n k) N := ⟨hst, ht⟩
      obtain ⟨hint, hb⟩ := hbound _ hsi _ hti
      exact dyadic_edge_measure_le (X := X) (Finset.mem_range.mp hk) hC hint hb
    _ = ((N * 2^n : ℕ) : ℝ) * (C * (5/12:ℝ)^n) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ = (N:ℝ) * C * (5/6:ℝ)^n := by
      have hp : (2:ℝ)^n * (5/12:ℝ)^n = (5/6:ℝ)^n := by
        rw [← mul_pow]
        congr 1
        norm_num
      have hcast : ((N * 2^n : ℕ) : ℝ) = (N:ℝ) * (2:ℝ)^n := by norm_cast
      rw [hcast]
      calc
        (N:ℝ) * (2:ℝ)^n * (C * (5/12:ℝ)^n) =
            (N:ℝ) * C * ((2:ℝ)^n * (5/12:ℝ)^n) := by ring
        _ = (N:ℝ) * C * (5/6:ℝ)^n := by rw [hp]

theorem badLevel_ae_eventually_not {N : ℕ} {C : ℝ}
    (hbound : ∀ s ∈ Icc (0:ℝ) N, ∀ t ∈ Icc s N,
      Integrable (fun ω => (X t ω - X s ω)^4) P ∧
      (∫ ω, (X t ω - X s ω)^4 ∂P) ≤ C * (t-s)^2) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ badLevel X N n := by
  let C₀ : ℝ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  have hb₀ : ∀ s ∈ Icc (0:ℝ) N, ∀ t ∈ Icc s N,
      Integrable (fun ω => (X t ω - X s ω)^4) P ∧
      (∫ ω, (X t ω - X s ω)^4 ∂P) ≤ C₀ * (t-s)^2 := by
    intro s hs t ht
    obtain ⟨hint, hb⟩ := hbound s hs t ht
    refine ⟨hint, hb.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg _)
  have hgeom : Summable (fun n : ℕ => (5/6:ℝ)^n) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hseries : Summable (fun n : ℕ => (N:ℝ) * C₀ * (5/6:ℝ)^n) :=
    hgeom.mul_left ((N:ℝ) * C₀)
  have hseriesENN : ∑' n : ℕ, ENNReal.ofReal ((N:ℝ) * C₀ * (5/6:ℝ)^n) < ∞ :=
    hseries.tsum_ofReal_lt_top
  have hprob : ∀ n : ℕ,
      P (badLevel X N n) ≤ ENNReal.ofReal ((N:ℝ) * C₀ * (5/6:ℝ)^n) := by
    intro n
    rw [← ofReal_measureReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal (badLevel_measure_le (X := X) hC₀ (hb₀))
  have hsum : ∑' n : ℕ, P (badLevel X N n) ≠ ∞ := by
    exact ne_top_of_le_ne_top hseriesENN.ne (tsum_le_tsum hprob)
  have hnull : P (limsup (badLevel X N) atTop) = 0 :=
    measure_limsup_atTop_eq_zero hsum
  rw [ae_iff]
  have heq : {ω | ¬ ∀ᶠ n : ℕ in atTop, ω ∉ badLevel X N n} =
      limsup (badLevel X N) atTop := by
    ext ω
    simp only [mem_limsup_iff_frequently_mem, Filter.Frequently, Set.mem_ofPred_eq]
  rw [heq]
  exact hnull

lemma ae_mem_goodPaths
    (hb : ∀ N : ℕ, ∃ C : ℝ, ∀ s ∈ Icc (0:ℝ) N, ∀ t ∈ Icc s N,
      Integrable (fun ω => (X t ω - X s ω)^4) P ∧
      (∫ ω, (X t ω - X s ω)^4 ∂P) ≤ C * (t-s)^2) :
    ∀ᵐ ω ∂P, ω ∈ goodPaths X := by
  have hN : ∀ N : ℕ, ∀ᵐ ω ∂P,
      ∀ᶠ n : ℕ in atTop, ω ∉ badLevel X N n := by
    intro N
    obtain ⟨C, hC⟩ := hb N
    exact badLevel_ae_eventually_not (X := X) hC
  filter_upwards [ae_all_iff.2 hN] with ω hω
  exact (mem_goodPaths_iff (X := X) ω).2 hω

theorem continuousVersion_eq_ae
    (hb : ∀ N : ℕ, ∃ C : ℝ, ∀ s ∈ Icc (0:ℝ) N, ∀ t ∈ Icc s N,
      Integrable (fun ω => (X t ω - X s ω)^4) P ∧
      (∫ ω, (X t ω - X s ω)^4 ∂P) ≤ C * (t-s)^2)
    {t : ℝ} (ht : 0 ≤ t) : continuousVersion X t =ᵐ[P] X t := by
  have hsample := endpoint_samples_converge_ae (X := X) hb ht
  have hgood := ae_mem_goodPaths (X := X) hb
  filter_upwards [hsample, hgood] with ω hsample hgood
  have hindex : Tendsto (fun j : ℕ => 3*j) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    refine Filter.eventually_atTop.2 ⟨b, ?_⟩
    intro j hj
    omega
  have hbase := modifiedSample_tendsto (X := X) (t := t) (ω := ω)
  have hcv : Tendsto (fun j : ℕ => X (sampleTime (3*j) t) ω) atTop
      (𝓝 (continuousVersion X t ω)) := by
    have h := hbase.comp hindex
    change Tendsto (fun j : ℕ => modifiedSample (X := X) (3*j) t ω) atTop
      (𝓝 (continuousVersion X t ω)) at h
    simpa [modifiedSample, not_lt_of_ge ht, hgood] using h
  exact tendsto_nhds_unique hcv hsample

omit [MeasurableSpace Ω] in
lemma continuousVersion_badPath {ω : Ω} (hω : ω ∉ goodPaths X) :
    ContinuousOn (fun t => continuousVersion X t ω) (Ici (0:ℝ)) := by
  have hconst : (fun t => continuousVersion X t ω) = fun _ => (0:ℝ) := by
    funext t
    unfold continuousVersion
    have hseq : (fun n => modifiedSample (X := X) n t ω) = fun _ => (0:ℝ) := by
      funext n
      simp [modifiedSample, hω]
    rw [hseq]
    exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0)).limUnder_eq
  rw [hconst]
  exact continuousOn_const

theorem exists_continuous_version
    (hm : ∀ t, Measurable (X t))
    (hb : ∀ N : ℕ, ∃ C : ℝ, ∀ s ∈ Icc (0:ℝ) N, ∀ t ∈ Icc s N,
      Integrable (fun ω => (X t ω - X s ω)^4) P ∧
      (∫ ω, (X t ω - X s ω)^4 ∂P) ≤ C * (t-s)^2) :
    ∃ Y : ℝ → Ω → ℝ,
      (∀ t, Measurable (Y t)) ∧
      (∀ t, 0 ≤ t → Y t =ᵐ[P] X t) ∧
      ∀ ω, ContinuousOn (fun t => Y t ω) (Ici (0:ℝ)) := by
  refine ⟨continuousVersion X, ?_⟩
  constructor
  · intro t
    exact measurable_continuousVersion (X := X) hm t
  constructor
  · intro t ht
    exact continuousVersion_eq_ae (X := X) hb ht
  · intro ω
    by_cases hω : ω ∈ goodPaths X
    · exact goodPath_continuousOn (X := X) hω
    · exact continuousVersion_badPath (X := X) hω

end
end Landau.Velocity.Walk
