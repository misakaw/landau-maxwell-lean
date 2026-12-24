module

public import Landau.DriftLimit

@[expose] public section

/-! An Itô integral specified by L² convergence of the noise sums alone.
The separate deterministic time integral is the usual Bochner integral.
On every finite interval this limit is unique up to almost sure equality. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {V : ℝ → Ω → Space d} {B : Axis d → ℝ → Ω → ℝ} {z : Ω → Space d}
  {b : Space d → Space d} {K : Diffusion d} {C T a : ℝ}

def stochasticSums (K : Diffusion d) (B : Axis d → ℝ → Ω → ℝ) (V : ℝ → Ω → Space d) :
    Sums d Ω := fun π N w => ∑ i ∈ Finset.range N,
      ∑ j, (B j (π (i+1)) w - B j (π i) w) • K j (π i) (V (π i) w)

structure IsItoIntegral (P : Measure Ω) (K : Diffusion d) (B : Axis d → ℝ → Ω → ℝ)
    (V : ℝ → Ω → Space d) (T : ℝ) (I : Ω → Space d) : Prop where
  measurable : Measurable I
  square : Square P I
  approx_meas : ∀ π N, Measurable (stochasticSums K B V π N)
  limit : MeanSquareLimit P T (stochasticSums K B V) I

theorem IsItoIntegral.unique {I J : Ω → Space d} (h : IsItoIntegral P K B V T I)
    (k : IsItoIntegral P K B V T J) (ht : 0 ≤ T) : I =ᵐ[P] J :=
  h.limit.unique k.limit ht h.measurable k.measurable h.approx_meas

structure ItoSolution (P : Measure Ω) (b : Space d → Space d) (K : Diffusion d)
    (B : Axis d → ℝ → Ω → ℝ) (V : ℝ → Ω → Space d) (z : Ω → Space d) : Prop
    extends IntegralEquation P b K B V z where
  moment : ∀ t, 0 ≤ t → Square P (V t)
  integral : ∀ T, 0 ≤ T → ∃ I, IsItoIntegral P K B V T I ∧
    ∀ w, V T w = z w + (∫ t in (0:ℝ)..T, b (V t w)) + I w

theorem IncrementControl.slope (h : IncrementControl P V C T)
    (hb : ∀ x y, b x - b y = a • (x-y)) :
    IncrementControl P (fun t w => b (V t w)) (a^2*C) T := by
  refine ⟨mul_nonneg (sq_nonneg _) h.nonneg,fun s t hs hst ht => ?_⟩
  have hi := h.increments _ _ hs hst ht
  simp only [hb,r2_smul,integral_const_mul,mul_assoc]
  exact ⟨hi.1.const_mul _,mul_le_mul_of_nonneg_left hi.2 (sq_nonneg _)⟩

theorem IncrementControl.square (h : IncrementControl P V C T) (hm : ∀ s, Measurable (V s))
    (hz : Square P (V 0)) (ht : t ∈ Icc 0 T) : Square P (V t) := by
  have hi := square_of_int ((hm t).sub (hm 0)) (h.increments 0 t le_rfl ht.1 ht.2).1
  exact (hi.add hz).ae (ae_of_all _ fun w => sub_add_cancel _ _)

omit [MeasurableSpace Ω] in
theorem sums_split (K : Diffusion d) (b : Space d → Space d) (B : Axis d → ℝ → Ω → ℝ)
    (V : ℝ → Ω → Space d) (z : Ω → Space d) (π : ℕ → ℝ) (N : ℕ) (w : Ω) :
    itoSum b K B V z π N w = z w + timeSums (fun t w => b (V t w)) π N w +
      stochasticSums K B V π N w := by
  simp only [itoSum,itoStep,timeSums,stochasticSums,Finset.sum_add_distrib,add_assoc]

theorem stochastic_meas (hK : ∀ i t, Continuous (K i t))
    (hB : ∀ i t, Measurable (B i t)) (hV : ∀ t, Measurable (V t)) (π : ℕ → ℝ) (N : ℕ) :
    Measurable (stochasticSums K B V π N) := by
  exact Finset.measurable_sum (Finset.range N) fun i _ => Finset.measurable_sum _ fun j _ =>
    ((hB j (π (i+1))).sub (hB j (π i))).smul ((hK j (π i)).measurable.comp (hV (π i)))

variable [IsProbabilityMeasure P]

theorem IntegralEquation.separate (h : IntegralEquation P b K B V z)
    (hz : Square P z) (hzm : Measurable z)
    (hK : ∀ i t, Continuous (K i t)) (hB : ∀ i t, Measurable (B i t))
    (hc : Continuous b) (hb : ∀ x y, b x - b y = a • (x-y))
    (hC : ∀ T, 0 ≤ T → ∃ C, IncrementControl P V C T) :
    ItoSolution P b K B V z := by
  have hv (t : ℝ) (ht : 0 ≤ t) : Square P (V t) := by
    obtain ⟨C,h₁⟩ := hC t ht
    exact h₁.square h.measurable (hz.ae h.initial.symm) ⟨ht,le_rfl⟩
  refine ⟨h,hv,fun T ht => ?_⟩
  let F := fun t w => b (V t w)
  have hf : ∀ t, Measurable (F t) := fun t => hc.measurable.comp (h.measurable t)
  have hg : ∀ w, ContinuousOn (fun t => F t w) (Ici 0) :=
    fun w => hc.comp_continuousOn (h.paths w)
  obtain ⟨C,h₁⟩ := hC T ht
  have hu := h₁.slope hb
  have hf₀ : Square P (F 0) := by
    have hh := (((hv _ le_rfl).sub (Square.const (0:Space d))).smul a).add
      (Square.const (b 0))
    refine hh.ae (ae_of_all _ fun w => ?_)
    exact (congrArg (· + b 0) (hb (V 0 w) 0).symm).trans (sub_add_cancel _ _)
  have hw := hu.time_square hf hg ht (fun _ ht => hu.square hf hf₀ ht)
  have hn := stochastic_meas hK hB h.measurable
  have hm := timePart_meas hf hg ht
  let I := fun w => V T w - z w - timePart F T w
  refine ⟨I,⟨((h.measurable T).sub hzm).sub hm,((hv T ht).sub hz).sub hw,hn,?_⟩,?_⟩
  · let Q := fun π N w => timeSums F π N w + stochasticSums K B V π N w
    have hl : MeanSquareLimit P T Q (fun w => V T w - z w) := by
      intro ε he
      obtain ⟨r,hr,hp⟩ := h.limit T ht ε he
      refine ⟨r,hr,fun π N hπ => ?_⟩
      simpa only [Small,Q,sums_split,F,sub_add_eq_sub_sub,add_assoc] using hp π N hπ
    have hk := hl.sub (hu.time_limit hf hg) ((h.measurable T).sub hzm) hm
      (fun π N => (timeSums_meas hf π N).add (hn π N)) (timeSums_meas hf)
    simpa only [I,Q,F,add_sub_cancel_left] using hk
  · intro w
    change V T w = z w + timePart F T w + (V T w - z w - timePart F T w)
    abel

end
end Landau.Velocity.Walk
