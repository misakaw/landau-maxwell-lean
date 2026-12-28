module
public import Sharp.MovingAnnulus28Tail
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}
namespace Moving
open Landau.Velocity.Atom Landau.Dynamics
variable [NeZero d] {E : Experiment d}
variable {I : ℕ → Type} [∀ n, Fintype (I n)]
    {A : ∀ n, Cloud (I n) d} {τ : ℕ → ℝ} {c : ℝ}

omit [NeZero d] in
private theorem annulusBump_cont_local (M : ℝ) :
    Continuous (annulusBump M : Space d → ℝ) := by
  unfold annulusBump
  fun_prop

theorem no_positive_ratio_cloud_approach (E : Experiment d) (hd : 2 ≤ d)
    (hB : MomentBound d) (hD : MixtureBound E) (hO : StrictOrder d)
    (j : Fin d) (hcpos : 0 < c)
    (ht : Tendsto τ atTop (𝓝[>] (0:ℝ)))
    (hs : ∀ n, Standard (A n).start)
    (hmin : ∀ n, MinDiffusion (A n).start (diffusivity (A n).start j))
    (hc : Tendsto (fun n => diffusivity (A n).start j / τ n) atTop (𝓝 c))
    (Cseq : ℕ → ℝ) (hC : Tendsto Cseq atTop (𝓝 ((d:ℝ)+1)))
    (hbad : ∀ n, Cseq n < ScaledD (E.pathLaw (A n).start) (τ n)) : False := by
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
  let slopeInv : ℝ → ℝ := fun t => ((Real.exp (2*t)-1)/t)⁻¹
  have hrecip : Tendsto slopeInv
      (𝓝[>] (0:ℝ)) (𝓝 (1/2:ℝ)) := by
    have h := Small.scale_slope
    simpa [slopeInv] using h.inv₀ (by norm_num : (2:ℝ) ≠ 0)
  let baseSeq : ℕ → ℝ := fun n => (1-θ₀)*(Cseq n*slopeInv (τ n))-price d θ₀
  have hbase : Tendsto baseSeq atTop (𝓝 ℓ) := by
    have h := (hC.mul (hrecip.comp ht)).const_mul (1-θ₀)
    have h' := h.sub_const (price d θ₀)
    have h'' : Tendsto baseSeq atTop
        (𝓝 ((1-θ₀)*(((d:ℝ)+1)*(1/2))-price d θ₀)) := by
      simpa [baseSeq] using h'
    have hlimEq : (1-θ₀)*(((d:ℝ)+1)*(1/2))-price d θ₀ = ℓ := by
      dsimp [ℓ,price,θ₀]
      ring
    rw [hlimEq] at h''
    exact h''
  have hlim : -α/4 < ℓ := by rw [show α=β*δ by dsimp [α,θ₀]; ring_nf] at hℓ; linarith
  have hbase_event : ∀ᶠ n in atTop, -α/4 < baseSeq n :=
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
  have hrepr : ∀ n, baseSeq n =
      ((1-θ₀)*Cseq n)/((Real.exp (2*τ n)-1)/τ n) - price d θ₀ := by
    intro n
    dsimp [baseSeq,slopeInv]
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
          α*annulusBump M (label j (τ n) ((A n).z k))) := by
    filter_upwards [hbase_event,hposEvent,hmassEvent] with n hb hn hm
    have hmix := mixture_excess (E := E) (D := A n) hD (hs n) hn hθ₀
    have hmixlo := excess_of_scaled (ν := E.pathLaw (A n).start)
      (C := Cseq n) (E.velocity_solution (hs n) hd).1 hn hθ₀ (hbad n)
    have hlower : -α/4 < excess (E.pathLaw (A n).start) θ₀ (τ n) := by
      rw [← hrepr n] at hmixlo
      exact lt_trans (by linarith only [hb]) hmixlo
    have hsmallγ' : γ*Mpen = α/16 := hsmallγ
    exact average_shift_from_entropy E (A n) j (τ n) θ₀ M α ε γ Mpen
      hα hεsmall hlower hmix hm hsmallγ'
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
    (annulusBump_cont_local M).continuousAt.tendsto.comp hV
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

/-- Atomic quadrature also transfers thresholds tending to the sharp
constant, while keeping the selected diffusivity coordinate unchanged. -/
theorem no_positive_ratio_flow_approach (E : Experiment d) (hd : 2 ≤ d)
    (hB : MomentBound d) (hD : MixtureBound E) (hO : StrictOrder d)
    (j : Fin d) (c k : ℝ) (hk : 0 < k)
    (τ : ℕ → ℝ) (ν : ℕ → Curve d)
    (ht : Tendsto τ atTop (𝓝[>] (0:ℝ))) (hpos : ∀ n, 0 < τ n)
    (hv : ∀ n, MomentFlow (ν n))
    (hmin : ∀ n, MinDiffusion ((ν n) 0) (diffusivity ((ν n) 0) j))
    (hratio : Tendsto (fun n => diffusivity ((ν n) 0) j / τ n) atTop (𝓝 c))
    (hlow : ∀ n, k*τ n ≤ diffusivity ((ν n) 0) j)
    (Cseq : ℕ → ℝ) (hC : Tendsto Cseq atTop (𝓝 ((d:ℝ)+1)))
    (hCnonneg : ∀ n, 0 ≤ Cseq n)
    (hbad : ∀ n, Cseq n < ScaledD (E.pathLaw ((ν n) 0)) (τ n)) : False := by
  have hratio_lower : ∀ n, k ≤ diffusivity ((ν n) 0) j / τ n := by
    intro n
    exact (le_div_iff₀ (hpos n)).2 (hlow n)
  have hkle : k ≤ c := ge_of_tendsto hratio (Eventually.of_forall hratio_lower)
  have hc : 0 < c := hk.trans_le hkle
  have hatom : ∀ n, ∃ ρ : Measure (Space d), Standard ρ ∧ FewAtoms ρ ∧
      (∀ i, diagonal ρ i = diagonal ((ν n) 0) i) ∧
      Cseq n < ScaledD (E.pathLaw ρ) (τ n) := by
    intro n
    have hstart := (hv n).normal 0 le_rfl
    set_option linter.style.haveILetI false in
      haveI : IsProbabilityMeasure ((ν n) 0) := hstart.prob
    obtain ⟨_,he⟩ := E.velocity_solution hstart hd
    have hcurve : (ν n) (τ n) = E.pathLaw ((ν n) 0) (τ n) :=
      (hv n).unique (E.velocity_solution hstart hd).1 he.symm (le_of_lt (hpos n))
    have hbadCurve : Cseq n < ScaledD (ν n) (τ n) := by
      have hbad' := hbad n
      unfold ScaledD dissipationAt at hbad' ⊢
      rw [← hcurve] at hbad'
      exact hbad'
    exact atomic_violation E hd (hv n) (hpos n) (hCnonneg n) hbadCurve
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
  have hbadB : ∀ n, Cseq n < ScaledD (E.pathLaw (B n).start) (τ n) := by
    intro n
    rw [hBstart n]
    exact hbadρ n
  exact no_positive_ratio_cloud_approach E hd hB hD hO j hc ht hstdB hminB
    hratioB Cseq hC hbadB

/-- A compact positive band of minimum diffusivities has a uniform strict
gap below the sharp short-time constant. -/
theorem finite_ratio_gap (E : Experiment d) (hd : 2 ≤ d)
    (hB : MomentBound d) (hD : MixtureBound E) (hO : StrictOrder d)
    (k K : ℝ) (hk : 0 < k) (_hK : k ≤ K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ ν : Curve d,
      MomentFlow ν → (∀ i, k*t ≤ diffusivity (ν 0) i) →
      (∀ i, MinDiffusion (ν 0) (diffusivity (ν 0) i) →
        diffusivity (ν 0) i ≤ K*t → ScaledD ν t ≤ (d:ℝ)+1-ε) := by
  classical
  let Cseq : ℕ → ℝ := fun n => (d:ℝ)+1-tick n
  have hC : Tendsto Cseq atTop (𝓝 ((d:ℝ)+1)) := by
    have hzero : Tendsto tick atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [Cseq] using tendsto_const_nhds.sub hzero
  have hCnonneg : ∀ n, 0 ≤ Cseq n := by
    intro n
    dsimp [Cseq]
    have hdn : (2:ℝ) ≤ d := by exact_mod_cast hd
    have htick := tick_le n
    linarith
  by_contra hgap
  have hfreq : ∀ n, ∃ᶠ t in 𝓝[>] (0:ℝ), ∃ ν : Curve d,
      MomentFlow ν ∧ (∀ i, k*t ≤ diffusivity (ν 0) i) ∧
      (∃ i : Fin d, MinDiffusion (ν 0) (diffusivity (ν 0) i) ∧
        diffusivity (ν 0) i ≤ K*t ∧ Cseq n < ScaledD ν t) := by
    intro n
    have hnot : ¬ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ ν : Curve d, MomentFlow ν →
        (∀ i, k*t ≤ diffusivity (ν 0) i) →
        (∀ i, MinDiffusion (ν 0) (diffusivity (ν 0) i) →
          diffusivity (ν 0) i ≤ K*t →
          ScaledD ν t ≤ (d:ℝ)+1-1/((n:ℝ)+1)) := by
      intro he
      apply hgap
      exact ⟨tick n, tick_pos n, by simpa [Cseq,tick] using he⟩
    push Not at hnot
    exact hnot
  have hpoint : ∀ n, ∃ t, 0 < t ∧ t < tick n ∧ ∃ ν : Curve d,
      MomentFlow ν ∧ (∀ i, k*t ≤ diffusivity (ν 0) i) ∧
      (∃ i : Fin d, MinDiffusion (ν 0) (diffusivity (ν 0) i) ∧
        diffusivity (ν 0) i ≤ K*t ∧ Cseq n < ScaledD ν t) := by
    intro n
    have hsmall : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < tick n := by
      have hlt0 : ∀ᶠ t in 𝓝 (0:ℝ), t < tick n := Iio_mem_nhds (tick_pos n)
      have hlt : ∀ᶠ t in 𝓝[>] (0:ℝ), t < tick n :=
        hlt0.filter_mono nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin, hlt] with t ht hlt
      exact ⟨by simpa using ht, hlt⟩
    obtain ⟨t,hν,ht⟩ := (hfreq n).and_eventually hsmall |>.exists
    exact ⟨t, ht.1, ht.2, hν⟩
  choose τ hτpos hτupper' ν hv hlow i hmin hup hbad using hpoint
  have hτupper : ∀ n, τ n ≤ tick n := fun n => (hτupper' n).le
  have htick : Tendsto tick atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hτzero : Tendsto τ atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htick ?_ ?_
    · exact Eventually.of_forall (fun n => (hτpos n).le)
    · exact Eventually.of_forall hτupper
  have hτ : Tendsto τ atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hτzero, Eventually.of_forall hτpos⟩
  let φ : ℕ → ℕ := id
  have hφ : Tendsto φ atTop atTop := tendsto_id
  have hposSeq : ∀ n, 0 < τ (φ n) := hτpos
  let τ₀ := τ ∘ φ
  let ν₀ := ν ∘ φ
  have ht₀ : Tendsto τ₀ atTop (𝓝[>] (0:ℝ)) := by
    simpa [τ₀] using hτ.comp hφ
  have hpos₀ : ∀ n, 0 < τ₀ n := fun n => hposSeq n
  have hrepeat : ∃ j : Fin d, ∃ᶠ n in atTop, i n = j := by
    by_contra hnone
    have hneqall : ∀ᶠ n in atTop, ∀ j : Fin d, i n ≠ j := by
      rw [eventually_all]
      exact fun j => not_frequently.mp (fun h' => hnone ⟨j,h'⟩)
    obtain ⟨n,hn⟩ := hneqall.exists
    exact hn (i n) rfl
  obtain ⟨j,hjfreq⟩ := hrepeat
  obtain ⟨ψ,hψ,hj⟩ := exists_seq_forall_of_frequently hjfreq
  let τ₁ := τ₀ ∘ ψ
  let ν₁ := ν₀ ∘ ψ
  have ht₁ : Tendsto τ₁ atTop (𝓝[>] (0:ℝ)) := by
    simpa [τ₁] using ht₀.comp hψ
  have hpos₁ : ∀ n, 0 < τ₁ n := fun n => hpos₀ (ψ n)
  have hmin₁ : ∀ n, MinDiffusion ((ν₁ n) 0) (diffusivity ((ν₁ n) 0) j) := by
    intro n
    simpa [ν₁,ν₀,φ,Function.comp_def,hj n] using hmin (φ (ψ n))
  have hlow₁ : ∀ n, k*τ₁ n ≤ diffusivity ((ν₁ n) 0) j := by
    intro n
    simpa [τ₁,τ₀,ν₁,ν₀,φ,Function.comp_def] using hlow (φ (ψ n)) j
  have hup₁ : ∀ n, diffusivity ((ν₁ n) 0) j ≤ K*τ₁ n := by
    intro n
    simpa [τ₁,τ₀,ν₁,ν₀,φ,Function.comp_def,hj n] using hup (φ (ψ n))
  let ratio₁ : ℕ → ℝ := fun n => diffusivity ((ν₁ n) 0) j / τ₁ n
  have hratioBounds : ∀ n, ratio₁ n ∈ Icc k K := by
    intro n
    constructor
    · exact (le_div_iff₀ (hpos₁ n)).2 (hlow₁ n)
    · exact (div_le_iff₀ (hpos₁ n)).2 (hup₁ n)
  obtain ⟨c,hc,χ,hχ,hratio⟩ :=
    (isCompact_Icc : IsCompact (Icc k K)).tendsto_subseq (x := ratio₁) hratioBounds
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
  have hup₂ : ∀ n, diffusivity ((ν₂ n) 0) j ≤ K*τ₂ n :=
    fun n => hup₁ (χ n)
  let Cseq₂ : ℕ → ℝ := fun n => Cseq (φ (ψ (χ n)))
  have hC₂ : Tendsto Cseq₂ atTop (𝓝 ((d:ℝ)+1)) := by
    exact hC.comp (hφ.comp (hψ.comp hχ.tendsto_atTop))
  have hbad₂ : ∀ n, Cseq₂ n < ScaledD (E.pathLaw ((ν₂ n) 0)) (τ₂ n) := by
    intro n
    have hb := hbad (φ (ψ (χ n)))
    have heq := flow_scaledD_eq_path E hd (hv (φ (ψ (χ n)))) (hpos₂ n)
    simpa [Cseq₂,τ₂,ν₂,τ₁,ν₁,τ₀,ν₀,Function.comp_def] using heq ▸ hb
  have hratio₂ : Tendsto (fun n => diffusivity ((ν₂ n) 0) j / τ₂ n) atTop (𝓝 c) := by
    simpa [ratio₁,τ₂,ν₂,τ₁,Function.comp_def] using hratio
  exact False.elim (no_positive_ratio_flow_approach E hd hB hD hO j c k hk
    τ₂ ν₂ ht₂ hpos₂ hflow₂ hmin₂ hratio₂ hlow₂ Cseq₂ hC₂
    (fun n => by simpa [Cseq₂] using hCnonneg (φ (ψ (χ n)))) hbad₂)

end Moving
end
end Landau.Sharp
