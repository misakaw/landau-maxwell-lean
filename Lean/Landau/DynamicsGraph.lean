module

public import Landau.Velocity
public import Landau.Root
public import Landau.VelocitySlice
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section

noncomputable section
namespace Landau.Dynamics

open MeasureTheory
open Filter Topology
open scoped RealInnerProductSpace LineDeriv SchwartzMap

variable {d : ℕ}

abbrev VelocityL2 (d : ℕ) := Lp ℝ 2 (volume : Measure (Landau.Velocity.Space d))
abbrev VelocityTest (d : ℕ) := 𝓢(Landau.Velocity.Space d, ℝ)

def testL2 (φ : VelocityTest d) : VelocityL2 d := φ.toLp 2

def coordTest (i : Fin d) (φ : VelocityTest d) : VelocityTest d :=
  ∂_{Landau.Velocity.e i} φ

def rotTest (i j : Fin d) (φ : VelocityTest d) : VelocityTest d :=
  SchwartzMap.smulLeftCLM ℝ (fun x : Landau.Velocity.Space d => x i) (coordTest j φ) -
    SchwartzMap.smulLeftCLM ℝ (fun x : Landau.Velocity.Space d => x j) (coordTest i φ)

/-- The coordinate and angular channels in the weighted Fisher graph norm. -/
abbrev GraphChannel (d : ℕ) := Fin d ⊕ (Fin d × Fin d)

namespace GraphChannel

def coord (i : Fin d) : GraphChannel d := Sum.inl i
def rot (i j : Fin d) : GraphChannel d := Sum.inr (i, j)

end GraphChannel

def graphTestDerivative (c : GraphChannel d) (φ : VelocityTest d) : VelocityTest d :=
  match c with
  | .inl i => coordTest i φ
  | .inr ij => rotTest ij.1 ij.2 φ

/-- The distributional dual quadratic form for one channel. Its supremum is
the squared L² norm of the weak derivative, with the indicated coefficient. -/
def graphDualReal (a : ℝ) (g : VelocityL2 d) (c : GraphChannel d)
    (φ : VelocityTest d) : ℝ :=
  a * (2 * (-⟪g, testL2 (graphTestDerivative c φ)⟫) - ‖testL2 φ‖ ^ 2)

def graphChannelEnergy (a : ℝ) (g : VelocityL2 d) (c : GraphChannel d) : ENNReal :=
  ⨆ φ : VelocityTest d, ENNReal.ofReal (graphDualReal a g c φ)

/-- Distributional graph energy on roots of densities. The weight can vary
by channel, so lower semicontinuity includes positive diagonal regularizations. -/
def graphEnergy (w : GraphChannel d → ℝ) (g : VelocityL2 d) : ENNReal :=
  ∑ c : GraphChannel d, graphChannelEnergy (w c) g c

@[simp] theorem coordTest_apply (i : Fin d) (φ : VelocityTest d)
    (x : Landau.Velocity.Space d) :
    coordTest i φ x = Landau.Velocity.D i φ x := by
  simp [coordTest, Landau.Velocity.D, SchwartzMap.lineDerivOp_apply_eq_fderiv]

@[simp] theorem rotTest_apply (i j : Fin d) (φ : VelocityTest d)
    (x : Landau.Velocity.Space d) :
    rotTest i j φ x = Landau.Velocity.rot i j φ x := by
  have hi : (fun y : Landau.Velocity.Space d => y i).HasTemperateGrowth := by
    change Function.HasTemperateGrowth
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i)
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).hasTemperateGrowth
  have hj : (fun y : Landau.Velocity.Space d => y j).HasTemperateGrowth := by
    change Function.HasTemperateGrowth
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j)
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).hasTemperateGrowth
  simp [rotTest, Landau.Velocity.rot, coordTest_apply,
    SchwartzMap.smulLeftCLM_apply_apply hi, SchwartzMap.smulLeftCLM_apply_apply hj]

/-- Schwartz tests are dense in the velocity L² space. -/
theorem testL2_dense : DenseRange (testL2 (d := d)) := by
  exact SchwartzMap.denseRange_toLpCLM (p := 2) (μ := volume) ENNReal.ofNat_ne_top

@[simp] theorem testL2_eq_memLp (φ : VelocityTest d) :
    testL2 φ = (φ.memLp 2 two_ne_zero).toLp φ := by
  simp [testL2, SchwartzMap.toLp_of_ne_zero]

/-- Each fixed dual test varies continuously with the L² root and the channel
weight. Taking the supremum therefore gives lower semicontinuity of one
distributional derivative energy. -/
theorem graphChannelEnergy_lsc (c : GraphChannel d) {g : ℕ → VelocityL2 d}
    {g₀ : VelocityL2 d} {w : ℕ → GraphChannel d → ℝ} {w₀ : GraphChannel d → ℝ}
    (hg : Tendsto g atTop (𝓝 g₀)) (hw : ∀ c, Tendsto (fun n => w n c) atTop (𝓝 (w₀ c))) :
    graphChannelEnergy (w₀ c) g₀ c ≤
      Filter.liminf (fun n => graphChannelEnergy (w n c) (g n) c) atTop := by
  apply iSup_le
  intro φ
  let term : VelocityL2 d × ℝ → ENNReal := fun p =>
    ENNReal.ofReal (graphDualReal p.2 p.1 c φ)
  have hreal : Continuous (fun p : VelocityL2 d × ℝ => graphDualReal p.2 p.1 c φ) := by
    dsimp [graphDualReal]
    fun_prop
  have hcont : Continuous term := ENNReal.continuous_ofReal.comp hreal
  have hterm : Tendsto (fun n => term (g n, w n c)) atTop
      (𝓝 (term (g₀, w₀ c))) :=
    hcont.continuousAt.tendsto.comp (hg.prodMk_nhds (hw c))
  have hpoint : ∀ n, term (g n, w n c) ≤ graphChannelEnergy (w n c) (g n) c := by
    intro n
    exact le_iSup_of_le φ le_rfl
  have hlim : Filter.liminf (fun n => term (g n, w n c)) atTop ≤
      Filter.liminf (fun n => graphChannelEnergy (w n c) (g n) c) atTop :=
    Filter.liminf_le_liminf (Eventually.of_forall hpoint)
  rw [hterm.liminf_eq] at hlim
  exact hlim

private theorem finset_sum_liminf_lower_bound {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ENNReal) :
    (∑ i ∈ s, Filter.liminf (fun n => f i n) atTop) ≤
      Filter.liminf (fun n => ∑ i ∈ s, f i n) atTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (add_le_add le_rfl ih).trans (ENNReal.le_liminf_add (f := atTop) _ _)

/-- Lower semicontinuity of the full weighted distributional Fisher graph
energy under strong L² convergence of roots and pointwise convergence of all
nonnegative channel weights. -/
theorem graphEnergy_lsc {g : ℕ → VelocityL2 d} {g₀ : VelocityL2 d}
    {w : ℕ → GraphChannel d → ℝ} {w₀ : GraphChannel d → ℝ}
    (hg : Tendsto g atTop (𝓝 g₀))
    (hw : ∀ c, Tendsto (fun n => w n c) atTop (𝓝 (w₀ c))) :
    graphEnergy w₀ g₀ ≤ Filter.liminf (fun n => graphEnergy (w n) (g n)) atTop := by
  classical
  have hchan (c : GraphChannel d) :
      graphChannelEnergy (w₀ c) g₀ c ≤
        Filter.liminf (fun n => graphChannelEnergy (w n c) (g n) c) atTop :=
    graphChannelEnergy_lsc c hg hw
  calc
    graphEnergy w₀ g₀ ≤
        ∑ c : GraphChannel d,
          Filter.liminf (fun n => graphChannelEnergy (w n c) (g n) c) atTop := by
      unfold graphEnergy
      exact Finset.sum_le_sum (fun c _ => hchan c)
    _ ≤ Filter.liminf
        (fun n => ∑ c : GraphChannel d, graphChannelEnergy (w n c) (g n) c) atTop :=
      finset_sum_liminf_lower_bound Finset.univ _
    _ = Filter.liminf (fun n => graphEnergy (w n) (g n)) atTop := by
      rfl

/-- A distributional weak derivative has exactly its classical L² norm in
the variational graph energy. The proof uses Schwartz density in L², so it
does not assume that the root itself is a Schwartz function. -/
theorem graphChannelEnergy_eq_of_weak (a : ℝ) (c : GraphChannel d)
    (g v : VelocityL2 d) (ha : 0 ≤ a)
    (hweak : ∀ φ : VelocityTest d,
      -⟪g, testL2 (graphTestDerivative c φ)⟫ = ⟪v, testL2 φ⟫) :
    graphChannelEnergy a g c = ENNReal.ofReal (a * ‖v‖ ^ 2) := by
  apply le_antisymm
  · apply iSup_le
    intro φ
    rw [graphDualReal, hweak φ]
    have hsquare : 0 ≤ ‖v - testL2 φ‖ ^ 2 := sq_nonneg ‖v - testL2 φ‖
    have hbound :
        a * (2 * ⟪v, testL2 φ⟫ - ‖testL2 φ‖ ^ 2) ≤ a * ‖v‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ ha
      have hid := norm_sub_sq_real v (testL2 φ)
      nlinarith
    exact ENNReal.ofReal_le_ofReal hbound
  · let ψ : ℕ → VelocityTest d := fun n =>
      Classical.choose (testL2_dense (d := d) |>.exists_dist_lt v
        (ε := (1 / ((n : ℝ) + 1))) (by positivity))
    have happrox (n : ℕ) : dist v (testL2 (ψ n)) < 1 / ((n : ℝ) + 1) := by
      exact Classical.choose_spec (testL2_dense (d := d) |>.exists_dist_lt v
        (ε := (1 / ((n : ℝ) + 1))) (by positivity))
    have hψ : Tendsto (fun n => testL2 (ψ n)) atTop (𝓝 v) := by
      apply Metric.tendsto_nhds.2
      intro ε hε
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
        (Iio_mem_nhds hε)] with n hn
      exact (dist_comm v (testL2 (ψ n))).symm ▸ (happrox n).trans hn
    have hreal : Continuous (fun t : VelocityL2 d =>
        a * (2 * ⟪v, t⟫ - ‖t‖ ^ 2)) := by
      fun_prop
    have hfun : Continuous (fun t : VelocityL2 d =>
        ENNReal.ofReal (a * (2 * ⟪v, t⟫ - ‖t‖ ^ 2))) :=
      ENNReal.continuous_ofReal.comp hreal
    have hval : Tendsto (fun n => ENNReal.ofReal
        (a * (2 * ⟪v, testL2 (ψ n)⟫ - ‖testL2 (ψ n)‖ ^ 2))) atTop
        (𝓝 (ENNReal.ofReal (a * ‖v‖ ^ 2))) := by
      have ht := hfun.continuousAt.tendsto.comp hψ
      convert ht using 1
      · funext n
        rfl
      · rw [real_inner_self_eq_norm_sq]
        congr 1
        ring_nf
    have hterm : Tendsto (fun n => ENNReal.ofReal (graphDualReal a g c (ψ n))) atTop
        (𝓝 (ENNReal.ofReal (a * ‖v‖ ^ 2))) := by
      convert hval using 1
      · funext n
        apply congrArg ENNReal.ofReal
        dsimp [graphDualReal]
        rw [hweak (ψ n)]
    apply le_of_tendsto hterm
    filter_upwards with n
    exact le_iSup_of_le (ψ n) le_rfl

/-- Weak coordinate and angular derivatives represented by genuine L²
functions. -/
def HasWeakGraphDerivatives (g : VelocityL2 d)
    (v : GraphChannel d → VelocityL2 d) : Prop :=
  ∀ c φ, -⟪g, testL2 (graphTestDerivative c φ)⟫ = ⟪v c, testL2 φ⟫

theorem graphEnergy_eq_of_weak (w : GraphChannel d → ℝ) (g : VelocityL2 d)
    (v : GraphChannel d → VelocityL2 d) (hw : ∀ c, 0 ≤ w c)
    (hweak : HasWeakGraphDerivatives g v) :
    graphEnergy w g = ∑ c : GraphChannel d, ENNReal.ofReal (w c * ‖v c‖ ^ 2) := by
  unfold graphEnergy
  apply Finset.sum_congr rfl
  intro c hc
  exact graphChannelEnergy_eq_of_weak (w c) c g (v c) (hw c) (hweak c)

def graphWeights (M : Fin d → ℝ) (q : ℝ) : GraphChannel d → ℝ
  | .inl i => M i
  | .inr _ => 1 / (2 * q)

def rootL2 {d : ℕ} {u : Landau.Velocity.Space d → ℝ}
    [IsProbabilityMeasure (Landau.Velocity.law u)]
    (h : Landau.Velocity.Regular u) : VelocityL2 d :=
  (Landau.Velocity.mem_root (d := d) (u := u) h.smooth).toLp
    (Landau.Velocity.root u)

def rootGraphDerivative {d : ℕ} {u : Landau.Velocity.Space d → ℝ}
    [IsProbabilityMeasure (Landau.Velocity.law u)]
    (h : Landau.Velocity.Regular u) (c : GraphChannel d) : VelocityL2 d :=
  match c with
  | .inl i =>
      (Landau.Velocity.mem_D_root (d := d) (u := u) h i).toLp
        (Landau.Velocity.D i (Landau.Velocity.root u))
  | .inr ij =>
      let i := ij.1
      let j := ij.2
      (Landau.Velocity.mem_rot_root (d := d) (u := u) h i j).toLp
        (Landau.Velocity.rot i j (Landau.Velocity.root u))

theorem regular_root_weak {d : ℕ} {u : Landau.Velocity.Space d → ℝ}
    [IsProbabilityMeasure (Landau.Velocity.law u)]
    (h : Landau.Velocity.Regular u) :
    HasWeakGraphDerivatives (rootL2 h) (rootGraphDerivative h) := by
  intro c φ
  have hφ : MemLp φ 2 volume := φ.memLp 2 two_ne_zero
  cases c with
  | inl i =>
      have hcoord : (coordTest i φ : Landau.Velocity.Space d → ℝ) =ᵐ[volume]
          Landau.Velocity.D i φ :=
        ae_of_all volume fun x => coordTest_apply i φ x
      have hDφ : MemLp (Landau.Velocity.D i φ) 2 volume := by
        exact (memLp_congr_ae hcoord).mp
          ((coordTest i φ).memLp 2 two_ne_zero (μ := volume))
      have htestD : testL2 (coordTest i φ) = hDφ.toLp (Landau.Velocity.D i φ) := by
        rw [testL2_eq_memLp]
        exact MemLp.toLp_congr ((coordTest i φ).memLp 2 two_ne_zero (μ := volume)) hDφ
          hcoord
      calc
        -⟪rootL2 h, testL2 (graphTestDerivative (Sum.inl i) φ)⟫ =
            -⟪(Landau.Velocity.mem_root h.smooth).toLp _,
              hDφ.toLp (Landau.Velocity.D i φ)⟫ := by
                rw [graphTestDerivative, rootL2, htestD]
        _ = ⟪(Landau.Velocity.mem_D_root h i).toLp _, hφ.toLp φ⟫ :=
          Landau.Velocity.weak_D i (Landau.Velocity.smooth_root h.smooth) (φ.smooth ⊤)
            (Landau.Velocity.mem_root h.smooth) hφ (Landau.Velocity.mem_D_root h i) hDφ
        _ = ⟪rootGraphDerivative h (Sum.inl i), testL2 φ⟫ := by
          rw [rootGraphDerivative, testL2_eq_memLp]
  | inr ij =>
      let i := ij.1
      let j := ij.2
      have hrot : (rotTest i j φ : Landau.Velocity.Space d → ℝ) =ᵐ[volume]
          Landau.Velocity.rot i j φ :=
        ae_of_all volume fun x => rotTest_apply i j φ x
      have hrotφ : MemLp (Landau.Velocity.rot i j φ) 2 volume := by
        exact (memLp_congr_ae hrot).mp
          ((rotTest i j φ).memLp 2 two_ne_zero (μ := volume))
      have htestRot : testL2 (rotTest i j φ) = hrotφ.toLp (Landau.Velocity.rot i j φ) := by
        rw [testL2_eq_memLp]
        exact MemLp.toLp_congr ((rotTest i j φ).memLp 2 two_ne_zero (μ := volume)) hrotφ
          hrot
      calc
        -⟪rootL2 h, testL2 (graphTestDerivative (Sum.inr (i,j)) φ)⟫ =
            -⟪(Landau.Velocity.mem_root h.smooth).toLp _,
              hrotφ.toLp (Landau.Velocity.rot i j φ)⟫ := by
                rw [graphTestDerivative, rootL2, htestRot]
        _ = ⟪(Landau.Velocity.mem_rot_root h i j).toLp _, hφ.toLp φ⟫ :=
          Landau.Velocity.weak_rot i j (Landau.Velocity.smooth_root h.smooth) (φ.smooth ⊤)
            (Landau.Velocity.mem_root h.smooth) hφ (Landau.Velocity.mem_rot_root h i j) hrotφ
        _ = ⟪rootGraphDerivative h (Sum.inr (i,j)), testL2 φ⟫ := by
          rw [rootGraphDerivative, testL2_eq_memLp]

theorem graphChannel_sum_decomp (F : GraphChannel d → ℝ) :
    (∑ c : GraphChannel d, F c) =
      (∑ i : Fin d, F (.coord i)) + ∑ i : Fin d, ∑ j : Fin d, F (.rot i j) := by
  simp [GraphChannel, GraphChannel.coord, GraphChannel.rot,
    Fintype.sum_sum_type, Fintype.sum_prod_type]

/-- On a smooth regular density, the graph energy is exactly one quarter of
the paper's Fisher functional. The factor four comes from differentiating
the square root of the density. -/
theorem regular_root_graphEnergy_eq_fisher_div_four
    {d : ℕ} {u : Landau.Velocity.Space d → ℝ}
    [IsProbabilityMeasure (Landau.Velocity.law u)]
    (h : Landau.Velocity.Regular u) (M : Fin d → ℝ) (q : ℝ)
    (hM : ∀ i, 0 ≤ M i) (hq : 0 < q) :
    graphEnergy (graphWeights M q) (rootL2 h) =
      ENNReal.ofReal (Landau.Velocity.fisher u M q / 4) := by
  have hw : ∀ c : GraphChannel d, 0 ≤ graphWeights M q c := by
    intro c
    cases c with
    | inl i => exact hM i
    | inr ij => simp [graphWeights]; positivity
  have hweak := regular_root_weak h
  rw [graphEnergy_eq_of_weak (graphWeights M q) (rootL2 h) (rootGraphDerivative h)
    hw hweak]
  have hnonneg : ∀ c : GraphChannel d, c ∈ Finset.univ →
      0 ≤ graphWeights M q c * ‖rootGraphDerivative h c‖ ^ 2 := by
    intro c hc
    exact mul_nonneg (hw c) (sq_nonneg _)
  rw [← ENNReal.ofReal_sum_of_nonneg hnonneg]
  have hcoord (i : Fin d) :
      ‖rootGraphDerivative h (Sum.inl i)‖ ^ 2 = Landau.Velocity.info u i / 4 := by
    have hi := Landau.Velocity.norm_D_root h i
    have hi' : 4 * ‖rootGraphDerivative h (Sum.inl i)‖ ^ 2 =
        Landau.Velocity.info u i := by
      simpa [rootGraphDerivative] using hi
    nlinarith
  have hrot (i j : Fin d) :
      ‖rootGraphDerivative h (Sum.inr (i,j))‖ ^ 2 =
        Landau.Velocity.energy u (Landau.Velocity.rot i j u) / 4 := by
    have hij := Landau.Velocity.norm_rot_root h i j
    have hij' : 4 * ‖rootGraphDerivative h (Sum.inr (i,j))‖ ^ 2 =
        Landau.Velocity.energy u (Landau.Velocity.rot i j u) := by
      simpa [rootGraphDerivative] using hij
    nlinarith
  have hsum :
      (∑ c : GraphChannel d, graphWeights M q c * ‖rootGraphDerivative h c‖ ^ 2) =
        Landau.Velocity.fisher u M q / 4 := by
    rw [graphChannel_sum_decomp]
    calc
      (∑ i : Fin d, graphWeights M q (.coord i) *
          ‖rootGraphDerivative h (.coord i)‖ ^ 2) +
          ∑ i : Fin d, ∑ j : Fin d, graphWeights M q (.rot i j) *
            ‖rootGraphDerivative h (.rot i j)‖ ^ 2 =
        (∑ i : Fin d, M i * (Landau.Velocity.info u i / 4)) +
          ∑ i : Fin d, ∑ j : Fin d,
            (1 / (2*q)) *
              (Landau.Velocity.energy u (Landau.Velocity.rot i j u) / 4) := by
        congr 1
        · apply Finset.sum_congr rfl
          intro i hi
          simp only [graphWeights, GraphChannel.coord]
          rw [hcoord]
        · apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          simp only [graphWeights, GraphChannel.rot]
          rw [hrot]
      _ = Landau.Velocity.fisher u M q / 4 := by
        simp only [Landau.Velocity.fisher, Landau.Velocity.Rotation.vMean,
          Landau.Angular.half]
        have hcoordSum :
            (∑ i : Fin d, M i * (Landau.Velocity.info u i / 4)) =
              (∑ i : Fin d, M i * Landau.Velocity.info u i) / 4 := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i hi
          ring
        have hrotSum :
            (∑ i : Fin d, ∑ j : Fin d,
              (1 / (2*q)) *
                (Landau.Velocity.energy u (Landau.Velocity.rot i j u) / 4)) =
              (∑ i : Fin d, ∑ j : Fin d,
                Landau.Velocity.energy u (Landau.Velocity.rot i j u)) / (2*q*4) := by
          calc
            _ = ∑ i : Fin d, ∑ j : Fin d,
                Landau.Velocity.energy u (Landau.Velocity.rot i j u) / (2*q*4) := by
              apply Finset.sum_congr rfl
              intro i hi
              apply Finset.sum_congr rfl
              intro j hj
              ring
            _ = _ := by
              rw [Finset.sum_div]
              apply Finset.sum_congr rfl
              intro i hi
              rw [Finset.sum_div]
        rw [hcoordSum, hrotSum]
        field_simp [ne_of_gt hq]
        ring
  rw [hsum]

end Landau.Dynamics

