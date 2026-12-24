module

public import Landau.Source
public import Landau.Nonnegative

@[expose] public section

/-! Integrating (20) in velocity gives precisely the functional (5). -/

namespace Landau.Velocity
open MeasureTheory Angular
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000

variable {d : ℕ} {u : Space d → ℝ} (M : Fin d → ℝ) (q : ℝ)
  (i j : Fin d)

theorem Mean.sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s : Finset ι}
    {a : ι → ℝ} {F : ι → Ω → ℝ} (h : ∀ i ∈ s, Mean μ (a i) (F i)) :
    Mean μ (∑ i ∈ s, a i) (fun x => ∑ i ∈ s, F i x) := by
  refine ⟨integrable_finsetSum s (fun i hi => (h i hi).integrable),?_⟩
  rw [integral_finsetSum _ (fun i hi => (h i hi).integrable)]
  exact Finset.sum_congr rfl fun i hi => (h i hi).value

theorem Mean.univ {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι]
    {a : ι → ℝ} {F : ι → Ω → ℝ} (h : ∀ i, Mean μ (a i) (F i)) :
    Mean μ (∑ i, a i) (fun x => ∑ i, F i x) := Mean.sum fun i _ => h i

theorem Mean.change_value {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b : ℝ} {f : Ω → ℝ} (h : Mean μ a f) (he : a = b) : Mean μ b f :=
  he ▸ h

theorem Mean.to_volume {a : ℝ} {f : Space d → ℝ} (h : Mean (law u) a f)
    (hu : Continuous u) :
    Mean volume a (fun x => Real.exp (u x)*f x) := by
  have hm := hu.rexp.measurable.ennreal_ofReal
  have he : ∀ᵐ x ∂(volume : Measure (Space d)), ENNReal.ofReal (Real.exp (u x)) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hv := h.value
  have hi := (integrable_withDensity_iff_integrable_smul' hm he).mp h.integrable
  unfold law at hv
  rw [integral_withDensity_eq_integral_toReal_smul hm he] at hv
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul] at hv hi
  exact ⟨hi,hv⟩

def averageCorrection (M : Fin d → ℝ) (u : Space d → ℝ) :=
  half (fun i j => (M i-M j)*(3*(info u i-info u j)-2*coupling u i j))

theorem averaged_split (hm : ∑ i, M i = (d:ℝ)) :
    averageCorrection M u = 2 * half (crossCost u M) +
      (d:ℝ) * ∑ i, (M i-1)*info u i := by
  have hh : half (fun i j => (M i-M j)*(info u i-info u j)) =
      (d:ℝ) * ∑ i, (M i-1)*info u i := by
    unfold half
    rw [Coordinate.differences M (info u) hm]
    ring
  rw [← hh,← half_mul,← half_add]
  exact half_congr fun i j => by unfold crossCost; ring

theorem first_coef (hq : 0 < q) (hd : q = (d:ℝ)-1) :
    (∑ i, (driftRate M q i + 2*M i)*info u i) -
      2/q*((d:ℝ)*∑ i,(M i-1)*info u i) =
      ∑ i, bCoef M q i * info u i := by
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold bCoef driftRate
  field_simp
  rw [hd]
  ring

namespace Regular
variable (h : Regular u)
include h

theorem mean_gamma : Mean (law u) (fisher u M q) (gamma (weights M q) u) := by
  have hc := Mean.univ (fun k => (mean_energy (h.score k)).scale (M k))
  have hr := (Rotation.mean_V h).scale (1/q)
  have he : gamma (weights M q) u = fun x =>
      (∑ k, M k*(D k u x)^2) + (1/q)*Rotation.V u x := by
    funext x
    unfold gamma carré
    rw [sum_weights]
    simp only [Rotation.V,pow_two,X,direction,Direction.act]
  rw [he]
  refine (hc.add hr).change_value ?_
  unfold fisher info
  ring

theorem mean_localEnergy :
    Mean volume (fisher u M q) (localEnergy (weights M q) u) :=
  (h.mean_gamma M q).to_volume h.smooth.continuous

theorem mean_angular :
    Mean (law u) (2/q^2*Rotation.nMean u) (angularSource q u) :=
  (Rotation.mean_N h).scale _

theorem mean_first :
    Mean (law u) (∑ i, (driftRate M q i + 2*M i)*info u i) (firstBlock M q u) :=
  Mean.univ fun i => (mean_energy (h.score i)).scale _

theorem mean_cart :
    Mean (law u) (∑ i, ∑ j, M i*M j*diagonalEnergy u i j) (cartBlock M u) :=
  Mean.univ fun i => Mean.univ fun j => (mean_energy (h.hess i j)).scale _

theorem mean_mixed :
    Mean (law u) (half (costGrad u M)) (mixedBlock M u) :=
  mean_half (fun i j => Mean.univ fun k => (mean_energy (h.grad i j k)).scale _)

variable [IsProbabilityMeasure (law u)]

theorem mean_correction :
    Mean (law u) (3*(info u i-info u j)-2*coupling u i j)
      (fun x => correction u x i j) := by
  have ha := (mean_energy (h.score j)).sub (mean_energy (h.score i))
  have hb := (mean_pair (h.score j) (h.grad i j i)).scale 2
  have hc := (mean_pair (h.score i) (h.grad i j j)).scale 2
  have hd := (mean_pair (h.spin i j) (h.hess i j)).scale 2
  have hm := (((ha.sub hb).sub hc).add hd)
  have hi := h.identity_seven i j
  unfold correction
  simp only [mul_assoc]
  refine hm.change_value ?_
  rw [hi.1,hi.2]
  unfold info coupling
  ring

theorem mean_adjust : Mean (law u) (averageCorrection M u) (adjust M u) :=
  mean_half (fun i j => (h.mean_correction i j).scale _)

theorem mean_finite (hm : ∑ i, M i = (d:ℝ)) (hq : 0 < q) (hd : q = (d:ℝ)-1) :
    Mean (law u) (phi u M q + 2/q^2*Rotation.nMean u) (finiteSource M q u) := by
  refine ((((h.mean_first M q).sub ((h.mean_cart M).scale 2)).sub
    ((h.mean_mixed M).scale (4/q))).sub ((h.mean_adjust M).scale (2/q))).change_value ?_
  rw [averaged_split M hm]
  unfold phi
  rw [← first_coef M q hq hd]
  ring

/-- The total integral of the source in (20), with no unproved scalar identity. -/
theorem mean_source (hm : ∑ i, M i = (d:ℝ)) (hq : 0 < q) (hd : q = (d:ℝ)-1) :
    Mean volume (phi u M q)
      (fun x => Real.exp (u x)*source (weights M q) (slide (driftRate M q)) u x) := by
  simp_rw [fun x => source_split M q x h.smooth]
  exact (((h.mean_finite M q hm hq hd).sub (h.mean_angular q)).change_value
    (by ring)).to_volume h.smooth.continuous

end Regular
end
end Landau.Velocity
