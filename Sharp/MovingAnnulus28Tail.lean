module
public import Sharp.MovingAnnulus28
public import Sharp.MovingExtract28
public import Sharp.AtomicWindow
public import Sharp.TagSupport
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.style.haveILetI false

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Moving
open Landau.Velocity.Atom Landau.Dynamics

variable [NeZero d] {j : Fin d} {θ M : ℝ} {ι : Type*} [Fintype ι]

def annulusBump (M : ℝ) (v : Space d) : ℝ := max (1-r2 v/M) 0

omit [NeZero d] in
private theorem annulusBump_bounds (hM : 0 < M) (v : Space d) :
    0 ≤ annulusBump M v ∧ annulusBump M v ≤ 1 ∧
      1-r2 v/M ≤ annulusBump M v := by
  have hr : 0 ≤ r2 v := r2_nonneg v
  constructor
  · exact le_max_right _ _
  constructor
  · unfold annulusBump
    have hq : 0 ≤ r2 v / M := div_nonneg hr hM.le
    exact max_le (by linarith) zero_le_one
  · unfold annulusBump
    exact le_max_left _ _

omit [NeZero d] in
private theorem annulusBump_eq_zero (hM : 0 < M) {v : Space d} (hv : M < r2 v) :
    annulusBump M v = 0 := by
  unfold annulusBump
  have hq : 1 < r2 v/M := (lt_div_iff₀ hM).2 (by simpa using hv)
  have h : 1-r2 v/M < 0 := sub_lt_zero.mpr hq
  exact max_eq_right (le_of_lt h)

omit [NeZero d] in
private theorem annulusBump_cont : Continuous (annulusBump M : Space d → ℝ) := by
  unfold annulusBump
  fun_prop

omit [NeZero d] in
theorem cloud_bump_mass (A : Cloud ι d) (hM : 0 < M) (L : ℝ)
    (hL : (∑ k, A.p k * r2 (label j t (A.z k))) ≤ L)
    (hLM : L ≤ M/2) :
    1/2 ≤ ∑ k, A.p k * annulusBump M (label j t (A.z k)) := by
  have hpoint (k : ι) :
      1-r2 (label j t (A.z k))/M ≤ annulusBump M (label j t (A.z k)) :=
    (annulusBump_bounds hM _).2.2
  have hs := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hpoint k) (A.positive k).le)
  have hs' : 1-(∑ k, A.p k*r2 (label j t (A.z k)))/M ≤
      ∑ k, A.p k*annulusBump M (label j t (A.z k)) := by
    calc
      1-(∑ k, A.p k*r2 (label j t (A.z k)))/M =
          ∑ k, A.p k * (1-r2 (label j t (A.z k))/M) := by
            have hdiv : (∑ k, A.p k*r2 (label j t (A.z k)))/M =
                ∑ k, A.p k*(r2 (label j t (A.z k))/M) := by
              rw [div_eq_mul_inv, Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro k hk
              simp only [div_eq_mul_inv]
              ring
            calc
              1-(∑ k, A.p k*r2 (label j t (A.z k)))/M =
                  (∑ k, A.p k) - ∑ k, A.p k*(r2 (label j t (A.z k))/M) := by
                    simp only [A.total, hdiv]
              _ = ∑ k, A.p k*(1-r2 (label j t (A.z k))/M) := by
                    rw [← Finset.sum_sub_distrib]
                    apply Finset.sum_congr rfl
                    intro k hk
                    ring
      _ ≤ _ := hs
  have hLM' : L ≤ (1/2)*M := by nlinarith [hLM]
  have hratio : (∑ k, A.p k*r2 (label j t (A.z k)))/M ≤ 1/2 :=
    (div_le_iff₀ hM).2 (hL.trans hLM')
  linarith

theorem average_shift_from_entropy (E : Experiment d) (A : Cloud ι d)
    (j : Fin d) (t θ M α ε γ Mpen : ℝ)
    (hα : 0 < α) (hεsmall : ε < α/8)
    (hlower : -α/4 < excess (E.pathLaw A.start) θ t)
    (hmix : excess (E.pathLaw A.start) θ t ≤
      ∑ k, A.p k * excess (tagFlow A k) θ t)
    (hmass : 1/2 ≤ ∑ k, A.p k * annulusBump M (label j t (A.z k)))
    (hsmallγ : γ*Mpen = α/16) :
    ε+γ*Mpen < ∑ k, A.p k *
      (excess (tagFlow A k) θ t + α*annulusBump M (label j t (A.z k))) := by
  have hshift : α/2 ≤ α*(∑ k, A.p k*annulusBump M (label j t (A.z k))) := by
    nlinarith only [hmass,hα]
  have hsumshift :
      (∑ k, A.p k*excess (tagFlow A k) θ t) +
        α*(∑ k, A.p k*annulusBump M (label j t (A.z k))) =
      ∑ k, A.p k*(excess (tagFlow A k) θ t+
        α*annulusBump M (label j t (A.z k))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [← hsumshift]
  nlinarith only [hlower,hmix,hshift,hsmallγ,hεsmall,hα,hsumshift]

variable {I : ℕ → Type} [∀ n, Fintype (I n)]
    {A : ∀ n, Cloud (I n) d} {τ : ℕ → ℝ}

theorem average_excess_shift_event (E : Experiment d) (hd : 2 ≤ d)
    (hD : MixtureBound E) (j : Fin d) (θ M α ε γ Mpen : ℝ)
    (base : ℝ → ℝ) (hθ : θ ∈ Ioo (0:ℝ) 1)
    (hα : 0 < α) (hεsmall : ε < α/8)
    (hsmallγ : γ*Mpen = α/16)
    (hbase : ∀ᶠ n in atTop, -α/4 < base (τ n))
    (hrepr : ∀ n, base (τ n) =
      ((1-θ)*((d:ℝ)+1))/((Real.exp (2*τ n)-1)/τ n) - price d θ)
    (hs : ∀ n, Standard (A n).start)
    (hbad : ∀ n, (d:ℝ)+1 < ScaledD (E.pathLaw (A n).start) (τ n))
    (hpos : ∀ᶠ n in atTop, 0 < τ n)
    (hmass : ∀ᶠ n in atTop, 1/2 ≤ ∑ k, (A n).p k *
      annulusBump M (label j (τ n) ((A n).z k))) :
    ∀ᶠ n in atTop, ε+γ*Mpen < ∑ k, (A n).p k *
      (excess (tagFlow (A n) k) θ (τ n) +
        α*annulusBump M (label j (τ n) ((A n).z k))) := by
  filter_upwards [hbase,hpos,hmass] with n hb hn hm
  have hmix := mixture_excess (E := E) (D := A n) hD (hs n) hn hθ
  have hmixlo := excess_of_scaled (ν := E.pathLaw (A n).start)
    (C := (d:ℝ)+1) (E.velocity_solution (hs n) hd).1 hn hθ (hbad n)
  have hlower : -α/4 < excess (E.pathLaw (A n).start) θ (τ n) := by
    rw [← hrepr n] at hmixlo
    exact lt_trans (by linarith only [hb]) hmixlo
  exact average_shift_from_entropy E (A n) j (τ n) θ M α ε γ Mpen
    hα hεsmall hlower hmix hm hsmallγ

theorem annulus_branch_upper (hd : 2 ≤ d) (A : Cloud ι d)
    (j : Fin d) (k : ι) (t θ M α γ K : ℝ)
    (hθ : θ ∈ Ioo (0:ℝ) 1) (hα : 0 < α) (hγ : 0 < γ) (hM : 0 < M)
    (hs : Standard A.start) (hmin : MinDiffusion A.start (diffusivity A.start j))
    (ht : 0 < t) (hθtime : 1/2 ≤ thermalFactor d (θ*t))
    (htime : 1/2 ≤ thermalFactor d t)
    (hK : ∀ σ : Measure (Space d), Good σ → Integrable weight σ →
      |H σ| ≤ K + γ/2*size σ) :
    excess (tagFlow A k) θ t + α*annulusBump M (label j t (A.z k)) ≤
      2*|K| + γ/2*penalty A j θ t k + α := by
  have hc1 := component_control hd hs ht htime hmin k
  have hc2 := component_control hd hs (mul_pos hθ.1 ht) hθtime hmin k
  have hi1 := component_integrable A j k t
  have hi2 := component_integrable A j k (θ*t)
  have hb1 := hK _ hc1.1 hi1
  have hb2 := hK _ hc2.1 hi2
  have hsz1 : 0 ≤ size (component A j k t) := size_nonneg _
  have hsz2 : 0 ≤ size (component A j k (θ*t)) := size_nonneg _
  have hbum := (annulusBump_bounds hM (label j t (A.z k))).2.1
  rw [increment_identity hd hs ht hθ.1 htime hθtime hmin k]
  unfold penalty
  have hH1 : H (component A j k (θ*t)) ≤
      |K| + γ/2*size (component A j k (θ*t)) := by
    have hb := (abs_le.mp hb2).2
    have hK' : K ≤ |K| := le_abs_self K
    nlinarith only [hb,hK']
  have hH0 : -H (component A j k t) ≤
      |K| + γ/2*size (component A j k t) := by
    have hb := (abs_le.mp hb1).1
    have hK' : K ≤ |K| := le_abs_self K
    nlinarith only [hb,hK']
  have hbum' : α*annulusBump M (label j t (A.z k)) ≤ α :=
    (mul_le_mul_of_nonneg_left hbum (le_of_lt hα)).trans_eq (by ring)
  have hγnonneg : 0 ≤ γ/2 := by positivity
  have hpenTail : γ/2 * (size (component A j k (θ*t)) + size (component A j k t)) ≤
      γ/2 * (r2 (label j t (A.z k)) + size (component A j k (θ*t)) +
        size (component A j k t)) := by
    apply mul_le_mul_of_nonneg_left _ hγnonneg
    nlinarith only [r2_nonneg (label j t (A.z k))]
  linarith only [hH1,hH0,hbum',hpenTail]

theorem annulus_limit_contradiction (hO : StrictOrder d) (j : Fin d)
    (c θ M α ε : ℝ) (hcpos : 0 < c) (hθ : θ ∈ Ioo (0:ℝ) 1)
    (β : ℝ) (hβ : 0 < β) (hstrict : ∀ v, r2 v ≤ M →
      increment j c θ v ≤ -β*(1-θ)) (hαeq : α = β*(1-θ))
    (hM : 0 < M) (hε : 0 < ε) (v : Space d)
    (f : ℕ → ℝ)
    (hconv : Tendsto f atTop (𝓝 (increment j c θ v + α*annulusBump M v)))
    (hbelow : ∀ n, ε ≤ f n) : False := by
  have hlim : ε ≤ increment j c θ v + α*annulusBump M v :=
    ge_of_tendsto hconv (Eventually.of_forall hbelow)
  by_cases hvM : r2 v ≤ M
  · have hstrictv := hstrict v hvM
    have hbv := (annulusBump_bounds hM v).2.1
    have hqpos : 0 ≤ β*(1-θ) := mul_nonneg hβ.le (sub_nonneg.mpr hθ.2.le)
    have hupper : increment j c θ v + α*annulusBump M v ≤ 0 := by
      rw [hαeq]
      nlinarith only [hstrictv,hbv,hqpos]
    linarith only [hlim,hupper,hε]
  · have hvM' : M < r2 v := lt_of_not_ge hvM
    have hbzero := annulusBump_eq_zero hM hvM'
    obtain ⟨β,hβ,hstrict⟩ := hO j c hcpos (r2 v)
    have hstrictv := hstrict θ hθ v le_rfl
    rw [hbzero] at hlim
    have hqpos : 0 < β*(1-θ) := mul_pos hβ (sub_pos.mpr hθ.2)
    have hupper : increment j c θ v ≤ 0 := by nlinarith only [hstrictv,hqpos]
    linarith only [hlim,hupper,hε]

variable {c : ℝ}

/-- A positive short-time violation cannot persist when its distinguished
diffusivity has a positive limiting ratio to time. -/
theorem no_positive_ratio_cloud_violation (E : Experiment d) (hd : 2 ≤ d)
    (hB : MomentBound d) (hD : MixtureBound E) (hO : StrictOrder d)
    (j : Fin d) (hcpos : 0 < c)
    (ht : Tendsto τ atTop (𝓝[>] (0:ℝ)))
    (hs : ∀ n, Standard (A n).start)
    (hmin : ∀ n, MinDiffusion (A n).start (diffusivity (A n).start j))
    (hc : Tendsto (fun n => diffusivity (A n).start j / τ n) atTop (𝓝 c))
    (hbad : ∀ n, (d:ℝ)+1 < ScaledD (E.pathLaw (A n).start) (τ n)) : False := by
  classical
  let L := (d:ℝ) + order d*(c+1)
  have hLpos : 0 < L := by
    dsimp [L]
    have hdR : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have ho := order_pos hd
    nlinarith only [hcpos, hdR, ho]
  let M := 2*L
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨β,hβ,hstrict⟩ := hO j c hcpos M
  -- Choose θ near one; the entropy-price mismatch is quadratic while
  -- the strict tangent penalty is linear in 1-θ.
  let δ₀ := min (1/2:ℝ) (β/(8*((d:ℝ)+1)))
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
  obtain ⟨δ,hδ,hδ'⟩ := exists_between hδ₀
  let θ₀ := 1-δ
  have hθ₀ : θ₀ ∈ Ioo (0:ℝ) 1 := by
    constructor <;> dsimp [θ₀] <;>
      linarith [hδ, hδ'.trans_le (min_le_left _ _)]
  have hδsmall : δ < β/(8*((d:ℝ)+1)) := hδ'.trans_le (min_le_right _ _)
  let α := β*(1-θ₀)
  have hα : 0 < α := by dsimp [α,θ₀]; nlinarith only [hβ,hδ]
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hθ₀.1)
  rw [Real.log_inv] at hlog
  have hlog' : Real.log θ₀ ≥ -δ/θ₀ := by
    have hrel : θ₀⁻¹-1 = δ/θ₀ := by
      dsimp [θ₀]
      have hδhalf : δ < (1:ℝ)/2 := hδ'.trans_le (min_le_left _ _)
      have hden : 1-δ ≠ 0 := ne_of_gt (by linarith [hδhalf])
      field_simp [hden]
      ring_nf
    have hb : -Real.log θ₀ ≤ δ/θ₀ := hlog.trans_eq hrel
    simpa [neg_div] using (neg_le.mp hb)
  have hθhalf : (1/2:ℝ) < θ₀ := by
    dsimp [θ₀]
    linarith [hδ'.trans_le (min_le_left _ _)]
  let ℓ := ((d:ℝ)+1)*(δ/2 + Real.log θ₀/2)
  have hℓ : -α/8 < ℓ := by
    have htheta : 0 < θ₀ := hθ₀.1
    have hquad : ℓ ≥ -((d:ℝ)+1)*δ^2 := by
      dsimp [ℓ]
      have hdenθ : 0 < 2*θ₀ := by positivity
      have hi : (2*θ₀)⁻¹ < 1 :=
        (inv_lt_one₀ hdenθ).2 (by nlinarith only [hθhalf])
      have hlogquad : δ/2 + Real.log θ₀/2 ≥ -δ^2/(2*θ₀) := by
        have hh : δ-δ/θ₀ ≤ δ+Real.log θ₀ := by
          convert add_le_add_left hlog' δ using 1 <;> ring_nf
        have hbase : (δ-δ/θ₀)/2 ≤ (δ+Real.log θ₀)/2 :=
          div_le_div_of_nonneg_right hh (by norm_num)
        have heq : δ/2+Real.log θ₀/2 = (δ+Real.log θ₀)/2 := by ring
        have hrel : δ-δ/θ₀ = -δ^2/θ₀ := by
          dsimp [θ₀]
          have hδhalf : δ < (1:ℝ)/2 := hδ'.trans_le (min_le_left _ _)
          have hden : 1-δ ≠ 0 := ne_of_gt (by linarith [hδhalf])
          field_simp [hden]
          ring_nf
        calc
          δ/2 + Real.log θ₀/2 = (δ+Real.log θ₀)/2 := heq
          _ ≥ (δ-δ/θ₀)/2 := hbase
          _ = -δ^2/(2*θ₀) := by rw [hrel]; ring_nf
      have hmul : δ^2/(2*θ₀) ≤ δ^2 := by
        have := mul_le_mul_of_nonneg_left (le_of_lt hi) (sq_nonneg δ)
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
      have hden : 0 ≤ (d:ℝ)+1 := by positivity
      have hq1 : ((d:ℝ)+1)*(-δ^2/(2*θ₀)) ≤
          ((d:ℝ)+1)*(δ/2+Real.log θ₀/2) :=
        mul_le_mul_of_nonneg_left hlogquad hden
      have hq2 : -((d:ℝ)+1)*δ^2 ≤ ((d:ℝ)+1)*(-δ^2/(2*θ₀)) := by
        have hneg : -δ^2 ≤ -(δ^2/(2*θ₀)) := neg_le_neg hmul
        convert mul_le_mul_of_nonneg_left hneg hden using 1 <;> ring_nf
      nlinarith only [hq1,hq2]
    have hden : 0 < (d:ℝ)+1 := by positivity
    have hsmall : ((d:ℝ)+1)*δ^2 < β*δ/8 := by
      have hm := mul_lt_mul_of_pos_right hδsmall (mul_pos hden hδ)
      have hcancel : (β/(8*((d:ℝ)+1))) * (((d:ℝ)+1)*δ) = β*δ/8 := by
        field_simp [ne_of_gt hden]
      nlinarith only [hm, hcancel]
    rw [show α=β*δ by dsimp [α,θ₀]; ring_nf]
    linarith only [hquad,hsmall]
  let base : ℝ → ℝ := fun t => ((d:ℝ)+1)*(δ*((Real.exp (2*t)-1)/t)⁻¹) - price d θ₀
  have hrecip : Tendsto (fun t : ℝ => ((Real.exp (2*t)-1)/t)⁻¹)
      (𝓝[>] (0:ℝ)) (𝓝 (1/2:ℝ)) := by
    have h := Small.scale_slope
    simpa using h.inv₀ (by norm_num : (2:ℝ) ≠ 0)
  have hbase : Tendsto base (𝓝[>] (0:ℝ)) (𝓝 ℓ) := by
    have h := hrecip.const_mul (((d:ℝ)+1)*δ)
    have h' := h.sub_const (price d θ₀)
    convert h' using 1 <;> simp [base, ℓ, price] <;> ring_nf
  have hlim : -α/4 < ℓ := by rw [show α=β*δ by dsimp [α,θ₀]; ring_nf] at hℓ; linarith
  have hbase_event : ∀ᶠ t in 𝓝[>] (0:ℝ), -α/4 < base t :=
    hbase.eventually (Ioi_mem_nhds hlim)
  have hratioBound : ∀ᶠ n in atTop,
      diffusivity (A n).start j / τ n ≤ c+1 :=
    (hc.eventually (gt_mem_nhds (lt_add_one c))).mono (fun n hn => le_of_lt hn)
  have hlabelBound : ∀ᶠ n in atTop,
      (∑ k, (A n).p k * r2 (label j (τ n) ((A n).z k))) ≤ L := by
    filter_upwards [ht.eventually self_mem_nhdsWithin, hratioBound] with n hn hr
    exact Cloud.moving_label_r2_le (A n) j hn hd (hs n) hr
  have hmass (n : ℕ) (hn : 0 < τ n)
      (hLn : (∑ k, (A n).p k * r2 (label j (τ n) ((A n).z k))) ≤ L) :
      1/2 ≤ ∑ k, (A n).p k * annulusBump M (label j (τ n) ((A n).z k)) := by
    apply cloud_bump_mass (A n) hM L hLn
    rw [show M/2 = L by dsimp [M]; ring]
  have hposEvent : ∀ᶠ n in atTop, 0 < τ n := ht.eventually self_mem_nhdsWithin
  have hmassEvent : ∀ᶠ n in atTop, 1/2 ≤ ∑ k, (A n).p k *
      annulusBump M (label j (τ n) ((A n).z k)) := by
    filter_upwards [hlabelBound,hposEvent] with n hln hn
    exact hmass n hn hln
  obtain ⟨Mpen,hMpen,hpen⟩ := average_energy (A := A) hd hB hs ht hc hθ₀.1
  let γ := α/(16*Mpen)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  let ε := α/16
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεsmall : ε < α/8 := by dsimp [ε]; nlinarith only [hα]
  obtain ⟨K,hK⟩ := bound_H hd (show 0 < γ/2 by positivity)
  have hsmallγ : γ*Mpen = α/16 := by dsimp [γ]; field_simp [ne_of_gt hMpen]
  have hrepr : ∀ n, base (τ n) =
      ((1-θ₀)*((d:ℝ)+1))/((Real.exp (2*τ n)-1)/τ n) - price d θ₀ := by
    intro n
    dsimp [base]
    rw [show δ=1-θ₀ by dsimp [θ₀]; ring_nf]
    ring_nf
  have hbranch_upper (n : ℕ) (k : I n)
      (hn : 0 < τ n) (hθtime : 1/2 ≤ thermalFactor d (θ₀*τ n))
      (htime : 1/2 ≤ thermalFactor d (τ n)) :
      excess (tagFlow (A n) k) θ₀ (τ n) + α*annulusBump M
          (label j (τ n) ((A n).z k)) ≤
        2*|K| + γ/2*penalty (A n) j θ₀ (τ n) k + α := by
    exact annulus_branch_upper hd (A n) j k (τ n) θ₀ M α γ K hθ₀ hα hγ hM
      (hs n) (hmin n) hn hθtime htime hK
  have hFavg : ∀ᶠ n in atTop,
      ε + γ*Mpen < ∑ k, (A n).p k *
        (excess (tagFlow (A n) k) θ₀ (τ n) +
          α*annulusBump M (label j (τ n) ((A n).z k))) :=
    average_excess_shift_event E hd hD j θ₀ M α ε γ Mpen base hθ₀ hα hεsmall
      hsmallγ (ht hbase_event) hrepr hs hbad hposEvent hmassEvent
  have hsel : ∀ᶠ n in atTop, ∃ k : I n,
      ε+γ*penalty (A n) j θ₀ (τ n) k <
        excess (tagFlow (A n) k) θ₀ (τ n) +
          α*annulusBump M (label j (τ n) ((A n).z k)) := by
    filter_upwards [hFavg,hpen] with n hn hp
    exact extract_penalty (A n) hγ hp hn
  have htimeEvent : ∀ᶠ n in atTop, 1/2 ≤ thermalFactor d (τ n) := by
    filter_upwards [(Small.factor_one d ht).eventually
      (lt_mem_nhds (by norm_num : (1/2:ℝ)<1))] with n hn
    exact le_of_lt hn
  have htimeθEvent : ∀ᶠ n in atTop, 1/2 ≤ thermalFactor d (θ₀*τ n) := by
    filter_upwards [(Small.factor_one d (time_mul hθ₀.1 ht)).eventually
      (lt_mem_nhds (by norm_num : (1/2:ℝ)<1))] with n hn
    exact le_of_lt hn
  let R := 4*(|K|+α+1)/γ
  have hR : 0 < R := by dsimp [R]; positivity
  have hRbound (n : ℕ) (k : I n) (hnpos : 0 < τ n)
      (htime : 1/2 ≤ thermalFactor d (τ n))
      (htimeθ : 1/2 ≤ thermalFactor d (θ₀*τ n))
      (hn : ε+γ*penalty (A n) j θ₀ (τ n) k <
        excess (tagFlow (A n) k) θ₀ (τ n) +
          α*annulusBump M (label j (τ n) ((A n).z k))) :
      r2 (label j (τ n) ((A n).z k)) ≤ R := by
    have hu := hbranch_upper n k hnpos htimeθ htime
    have hPnonneg : 0 ≤ penalty (A n) j θ₀ (τ n) k := penalty_nonneg _ _ _ _ _
    have hgap : γ/2*penalty (A n) j θ₀ (τ n) k < 2*|K|+α := by
      nlinarith only [hn,hu,hε]
    have hRbig : 2*|K|+α < γ/2*R := by
      dsimp [R]
      field_simp [ne_of_gt hγ]
      nlinarith only [abs_nonneg K,hα]
    have hp : penalty (A n) j θ₀ (τ n) k < R := by
      nlinarith only [hgap,hRbig,hγ]
    unfold penalty at hp
    have hsize1 := size_nonneg (component (A n) j k (θ₀*τ n))
    have hsize0 := size_nonneg (component (A n) j k (τ n))
    nlinarith only [hp,hsize1,hsize0,r2_nonneg (label j (τ n) ((A n).z k))]
  have hselAll : ∀ᶠ n in atTop, ∃ k : I n,
      ε+γ*penalty (A n) j θ₀ (τ n) k <
        excess (tagFlow (A n) k) θ₀ (τ n) + α*annulusBump M
          (label j (τ n) ((A n).z k)) ∧
      0 < τ n ∧ 1/2 ≤ thermalFactor d (τ n) ∧
        1/2 ≤ thermalFactor d (θ₀*τ n) := by
    filter_upwards [hsel,hposEvent,htimeEvent,htimeθEvent] with n hsₙ hp ht₀ htθ
    obtain ⟨k,hk⟩ := hsₙ
    exact ⟨k,hk,hp,ht₀,htθ⟩
  obtain ⟨φ,hφ,hselSeq⟩ := exists_seq_forall_of_frequently hselAll.frequently
  choose k hk hnpos htime htimeθ using hselSeq
  let V : ℕ → Space d := fun n => label j (τ (φ n)) ((A (φ n)).z (k n))
  have hVball : ∀ n, V n ∈ Metric.closedBall (0:Space d) (Real.sqrt R) := by
    intro n
    rw [Metric.mem_closedBall,dist_zero_right]
    exact Real.le_sqrt_of_sq_le ((Walk.norm_sq _).trans
      (hRbound (φ n) (k n) (hnpos n) (htime n) (htimeθ n) (hk n)))
  obtain ⟨v,_,ψ,hψ,hV⟩ := (isCompact_closedBall (0:Space d) (Real.sqrt R)).tendsto_subseq
    (x := V) hVball
  let σ := φ ∘ ψ
  have hσ : Tendsto σ atTop atTop := hφ.comp hψ.tendsto_atTop
  have hinc := increment_limit (I := fun n => I (σ n)) (B := fun n => A (σ n))
    (k := fun n => k (ψ n)) hd (fun n => hs (σ n)) (fun n => hmin (σ n))
    (ht.comp hσ) (hc.comp hσ) (by simpa [V,σ,Function.comp_def] using hV) hθ₀.1
  have hbump : Tendsto (fun n => annulusBump M (V (ψ n))) atTop
      (𝓝 (annulusBump M v)) :=
    (annulusBump_cont.continuousAt.tendsto.comp hV)
  have hFconv : Tendsto
      (fun n => excess (tagFlow (A (σ n)) (k (ψ n))) θ₀ (τ (σ n)) +
        α*annulusBump M (V (ψ n))) atTop
      (𝓝 (increment j c θ₀ v + α*annulusBump M v)) := by
    exact hinc.add (hbump.const_mul α)
  have hbelow : ∀ n, ε ≤ excess (tagFlow (A (σ n)) (k (ψ n))) θ₀ (τ (σ n)) +
      α*annulusBump M (V (ψ n)) := by
    intro n
    have hkn := hk (ψ n)
    change ε + γ*penalty (A (σ n)) j θ₀ (τ (σ n)) (k (ψ n)) <
      excess (tagFlow (A (σ n)) (k (ψ n))) θ₀ (τ (σ n)) +
        α*annulusBump M (V (ψ n)) at hkn
    exact le_trans (le_add_of_nonneg_right
      (mul_nonneg hγ.le (penalty_nonneg _ _ _ _ _))) (le_of_lt hkn)
  exact annulus_limit_contradiction hO j c θ₀ M α ε hcpos hθ₀ β hβ
    (fun w hw => hstrict θ₀ hθ₀ w hw) rfl hM hε v _ hFconv hbelow

/-- Atomic quadrature transfers a violating moment-flow sequence to the
finite Cloud setting while preserving its selected directional diffusivity. -/
theorem no_positive_ratio_flow_violation (E : Experiment d) (hd : 2 ≤ d)
    (hB : MomentBound d) (hD : MixtureBound E) (hO : StrictOrder d)
    (j : Fin d) (c k : ℝ) (hk : 0 < k)
    (τ : ℕ → ℝ) (ν : ℕ → Curve d)
    (ht : Tendsto τ atTop (𝓝[>] (0:ℝ))) (hpos : ∀ n, 0 < τ n)
    (hv : ∀ n, MomentFlow (ν n))
    (hmin : ∀ n, MinDiffusion ((ν n) 0) (diffusivity ((ν n) 0) j))
    (hratio : Tendsto (fun n => diffusivity ((ν n) 0) j / τ n) atTop (𝓝 c))
    (hlow : ∀ n, k*τ n ≤ diffusivity ((ν n) 0) j)
    (hbad : ∀ n, (d:ℝ)+1 < ScaledD (E.pathLaw ((ν n) 0)) (τ n)) : False := by
  have hratio_lower : ∀ n, k ≤ diffusivity ((ν n) 0) j / τ n := by
    intro n
    exact (le_div_iff₀ (hpos n)).2 (hlow n)
  have hkle : k ≤ c := ge_of_tendsto hratio (Eventually.of_forall hratio_lower)
  have hc : 0 < c := hk.trans_le hkle
  have hatom : ∀ n, ∃ ρ : Measure (Space d), Standard ρ ∧ FewAtoms ρ ∧
      (∀ i, diagonal ρ i = diagonal ((ν n) 0) i) ∧
      (d:ℝ)+1 < ScaledD (E.pathLaw ρ) (τ n) := by
    intro n
    have hstart := (hv n).normal 0 le_rfl
    letI : IsProbabilityMeasure ((ν n) 0) := hstart.prob
    obtain ⟨_,he⟩ := E.velocity_solution hstart hd
    have hcurve : (ν n) (τ n) = E.pathLaw ((ν n) 0) (τ n) :=
      (hv n).unique (E.velocity_solution hstart hd).1 he.symm (le_of_lt (hpos n))
    have hbadCurve : (d:ℝ)+1 < ScaledD (ν n) (τ n) := by
      have hbad' := hbad n
      unfold ScaledD dissipationAt at hbad' ⊢
      rw [← hcurve] at hbad'
      exact hbad'
    exact atomic_violation E hd (hv n) (hpos n) (by positivity) hbadCurve
  choose ρ hρ hfew hdiag hbadρ using hatom
  have hdiff : ∀ n i, diffusivity (ρ n) i = diffusivity ((ν n) 0) i := by
    intro n i
    unfold diffusivity
    rw [hdiag n i]
  have hcloud : ∀ n, ∃ S : Finset (Space d), ∃ B : Cloud (↥S) d,
      B.start = ρ n := by
    intro n
    obtain ⟨S,_,B,hB⟩ := (hfew n).cloud (hρ n).prob
    exact ⟨S,B,hB⟩
  choose S B hBstart using hcloud
  have hstdB : ∀ n, Standard (B n).start := by
    intro n
    rw [hBstart n]
    exact hρ n
  have hminB : ∀ n, MinDiffusion (B n).start (diffusivity (B n).start j) := by
    intro n
    rcases hmin n with ⟨h0,h1,h2⟩
    refine ⟨?_,?_,?_⟩
    · rw [hBstart n,hdiff n j]
      exact h0
    · rw [hBstart n,hdiff n j]
      exact h1
    · intro i
      rw [hBstart n,hdiff n j,hdiff n i]
      exact h2 i
  have hratioB : Tendsto (fun n => diffusivity (B n).start j / τ n) atTop (𝓝 c) := by
    apply hratio.congr'
    filter_upwards with n
    rw [hBstart n,hdiff n j]
  have hbadB : ∀ n, (d:ℝ)+1 < ScaledD (E.pathLaw (B n).start) (τ n) := by
    intro n
    rw [hBstart n]
    exact hbadρ n
  exact no_positive_ratio_cloud_violation E hd hB hD hO j hc ht hstdB hminB
    hratioB hbadB

theorem flow_scaledD_eq_path (E : Experiment d) (hd : 2 ≤ d)
    {ν : Curve d} (hv : MomentFlow ν) {t : ℝ} (ht : 0 < t) :
    ScaledD ν t = ScaledD (E.pathLaw (ν 0)) t := by
  have hs := hv.normal 0 le_rfl
  letI : IsProbabilityMeasure (ν 0) := hs.prob
  obtain ⟨hp,he⟩ := E.velocity_solution hs hd
  have hcurve : ν t = E.pathLaw (ν 0) t := hv.unique hp he.symm ht.le
  unfold ScaledD dissipationAt
  rw [hcurve]

theorem annulus (E : Experiment d) (hd : 2 ≤ d)
    (hB : MomentBound d) (hD : MixtureBound E) (hO : StrictOrder d)
    (k : ℝ) (hk : 0 < k) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ ν : Curve d, MomentFlow ν →
      (∀ i, k*t ≤ diffusivity (ν 0) i) →
        ScaledD ν t ≤ (d:ℝ)+1 := by
  by_contra h
  have hfreq : ∃ᶠ t in 𝓝[>] (0:ℝ), ∃ ν : Curve d, MomentFlow ν ∧
      (∀ i, k*t ≤ diffusivity (ν 0) i) ∧
      (d:ℝ)+1 < ScaledD ν t := by
    refine (not_eventually.mp h).mono ?_
    intro t ht
    push Not at ht
    exact ht
  obtain ⟨τ,hτ,hbadData⟩ := exists_seq_forall_of_frequently hfreq
  choose ν hv hlow hbad using hbadData
  have hτpos : ∀ᶠ n in atTop, 0 < τ n := hτ.eventually self_mem_nhdsWithin
  have hnarrow : ∀ᶠ n in atTop, ∀ ξ : Curve d, MomentFlow ξ →
      (d:ℝ)+1 < ScaledD ξ (τ n) →
      ∃ i : Fin d, MinDiffusion (ξ 0) (diffusivity (ξ 0) i) ∧
        diffusivity (ξ 0) i < (7/25*relaxationRate d)*τ n :=
    hτ (Small.narrow_violation hd)
  have hselect : ∀ᶠ n in atTop, ∃ i : Fin d,
      MinDiffusion ((ν n) 0) (diffusivity ((ν n) 0) i) ∧
      diffusivity ((ν n) 0) i < (7/25*relaxationRate d)*τ n := by
    filter_upwards [hnarrow] with n hn
    exact hn (ν n) (hv n) (hbad n)
  have hgood : ∀ᶠ n in atTop, 0 < τ n ∧ ∃ i : Fin d,
      MinDiffusion ((ν n) 0) (diffusivity ((ν n) 0) i) ∧
      diffusivity ((ν n) 0) i < (7/25*relaxationRate d)*τ n :=
    hτpos.and hselect
  obtain ⟨φ,hφ,hgoodSeq⟩ := exists_seq_forall_of_frequently hgood.frequently
  have hposSeq : ∀ n, 0 < τ (φ n) := fun n => (hgoodSeq n).1
  choose i hmin hsmall using fun n => (hgoodSeq n).2
  have hrepeat : ∃ j : Fin d, ∃ᶠ n in atTop, i n = j := by
    by_contra hnone
    have hneqall : ∀ᶠ n in atTop, ∀ j : Fin d, i n ≠ j := by
      rw [eventually_all]
      exact fun j => not_frequently.mp (fun h' => hnone ⟨j,h'⟩)
    obtain ⟨n,hn⟩ := hneqall.exists
    exact hn (i n) rfl
  obtain ⟨j,hjfreq⟩ := hrepeat
  obtain ⟨ψ,hψ,hj⟩ := exists_seq_forall_of_frequently hjfreq
  let τ₁ := τ ∘ φ ∘ ψ
  let ν₁ := ν ∘ φ ∘ ψ
  have hφψ : Tendsto (φ ∘ ψ) atTop atTop := hφ.comp hψ
  have ht₁ : Tendsto τ₁ atTop (𝓝[>] (0:ℝ)) := by
    simpa [τ₁,Function.comp_def] using hτ.comp hφψ
  have hpos₁ : ∀ n, 0 < τ₁ n := fun n => hposSeq (ψ n)
  have hmin₁ : ∀ n, MinDiffusion ((ν₁ n) 0) (diffusivity ((ν₁ n) 0) j) := by
    intro n
    have hm := hmin (ψ n)
    have hcoord := hj n
    simpa [ν₁,Function.comp_def,hcoord] using hm
  have hlow₁ : ∀ n, k*τ₁ n ≤ diffusivity ((ν₁ n) 0) j := by
    intro n
    have := hlow (φ (ψ n)) j
    simpa [τ₁,ν₁,Function.comp_def] using this
  have hsmall₁ : ∀ n, diffusivity ((ν₁ n) 0) j <
      (7/25*relaxationRate d)*τ₁ n := by
    intro n
    have := hsmall (ψ n)
    simpa [τ₁,ν₁,Function.comp_def,hj n] using this
  have hbad₁ : ∀ n, (d:ℝ)+1 < ScaledD (E.pathLaw ((ν₁ n) 0)) (τ₁ n) := by
    intro n
    have hb := hbad (φ (ψ n))
    have heq := flow_scaledD_eq_path E hd (hv (φ (ψ n))) (hposSeq (ψ n))
    have hb' : (d:ℝ)+1 < ScaledD (E.pathLaw ((ν (φ (ψ n))) 0)) (τ (φ (ψ n))) :=
      heq ▸ hb
    simpa [τ₁,ν₁,Function.comp_def] using hb'
  let ratio₁ : ℕ → ℝ := fun n => diffusivity ((ν₁ n) 0) j / τ₁ n
  have hratioBounds : ∀ n, ratio₁ n ∈ Icc k (7/25*relaxationRate d) := by
    intro n
    constructor
    · exact (le_div_iff₀ (hpos₁ n)).2 (hlow₁ n)
    · exact le_of_lt ((div_lt_iff₀ (hpos₁ n)).2 (hsmall₁ n))
  obtain ⟨c,hc,χ,hχ,hratio⟩ :=
    (isCompact_Icc : IsCompact (Icc k (7/25*relaxationRate d))).tendsto_subseq
      (x := ratio₁) hratioBounds
  let τ₂ := τ₁ ∘ χ
  let ν₂ := ν₁ ∘ χ
  have ht₂ : Tendsto τ₂ atTop (𝓝[>] (0:ℝ)) := by
    simpa [τ₂] using ht₁.comp hχ.tendsto_atTop
  have hpos₂ : ∀ n, 0 < τ₂ n := fun n => hpos₁ (χ n)
  have hflow₂ : ∀ n, MomentFlow (ν₂ n) := fun n => hv (φ (ψ (χ n)))
  have hmin₂ : ∀ n, MinDiffusion ((ν₂ n) 0) (diffusivity ((ν₂ n) 0) j) :=
    fun n => hmin₁ (χ n)
  have hlow₂ : ∀ n, k*τ₂ n ≤ diffusivity ((ν₂ n) 0) j :=
    fun n => hlow₁ (χ n)
  have hbad₂ : ∀ n, (d:ℝ)+1 < ScaledD (E.pathLaw ((ν₂ n) 0)) (τ₂ n) :=
    fun n => hbad₁ (χ n)
  have hratio₂ : Tendsto (fun n => diffusivity ((ν₂ n) 0) j / τ₂ n) atTop (𝓝 c) := by
    simpa [ratio₁,τ₂,ν₂,τ₁,ν₁,Function.comp_def] using hratio
  exact no_positive_ratio_flow_violation E hd hB hD hO j c k hk τ₂ ν₂ ht₂ hpos₂
    hflow₂ hmin₂ hratio₂ hlow₂ hbad₂

end Moving
end
end Landau.Sharp
