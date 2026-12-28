module
public import Sharp.MomentLaw28Pair
public import Sharp.Poly28Law
@[expose] public section

namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Atom MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option linter.style.haveILetI false

namespace MomentLaw28

/-- Local-in-time version of the compact-test limit lemma. The Lyapunov bound
grows with time, so a single global dominating constant is not available. -/
theorem time_limit_local {F G : ℝ → ℝ} {A B : ℕ → ℝ → ℝ}
    {b C t : ℝ}
    (hc : ∀ n, ContinuousOn (A n) (Ici (0:ℝ)))
    (hg : ContinuousOn G (Ioi (0:ℝ)))
    (he : ∀ n, TimeEquation (A n) (B n))
    (hb : ∀ n s, s ∈ Icc (0:ℝ) b → ‖B n s‖ ≤ C)
    (hA : ∀ s, 0 ≤ s → Tendsto (fun n => A n s) atTop (𝓝 (F s)))
    (hB : ∀ s, 0 ≤ s → Tendsto (fun n => B n s) atTop (𝓝 (G s)))
    (ht : 0 < t) (htb : t+1 ≤ b) : HasDerivAt F (G t) t := by
  have hhalf : 0 < t/2 := half_pos ht
  have ht' := half_lt_self ht
  have hbalance (x : ℝ) (hx : t/2 ≤ x) (hxb : x ≤ b) :
      F x-F (t/2) = ∫ y in Icc (t/2) x, G y := by
    have hi (n : ℕ) := (he n).integrable (hc n) hhalf hx
    have hlim := tendsto_integral_of_dominated_convergence
      (μ := volume.restrict (Icc (t/2) x)) (F := B) (f := G) (fun _ => C)
      (fun n => (hi n).aestronglyMeasurable) (integrable_const _)
      (fun n => (ae_restrict_mem measurableSet_Icc).mono fun y hy =>
        hb n y ⟨hhalf.le.trans hy.1,hy.2.trans hxb⟩)
      ((ae_restrict_mem measurableSet_Icc).mono fun y hy => hB y (hhalf.le.trans hy.1))
    have hx0 : 0 ≤ x := hhalf.le.trans hx
    have hF := (hA x hx0).sub (hA _ hhalf.le)
    exact tendsto_nhds_unique (hF.congr' (Eventually.of_forall fun n =>
      (he n).balance (hc n) hhalf hx)) hlim
  have hs : Icc (t/2) t ⊆ Ioi (0:ℝ) := fun _ hx => hhalf.trans_le hx.1
  have hi := (hg.mono hs).intervalIntegrable_of_Icc (μ := volume) ht'.le
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    (hg.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hg.continuousAt (Ioi_mem_nhds ht))
  apply (hd.add_const (F (t/2))).congr_of_eventuallyEq
  have hbnear : ∀ᶠ x in 𝓝 t, x < b :=
    Iio_mem_nhds (lt_of_lt_of_le (by linarith : t < t+1) htb)
  filter_upwards [lt_mem_nhds ht',hbnear] with x hx hxB
  have hx' : t/2 ≤ x := le_of_lt hx
  have hxb : x ≤ b := le_of_lt hxB
  rw [intervalIntegral.integral_of_le hx',← integral_Icc_eq_integral_Ioc,
    ← hbalance x hx' hxb,sub_add_cancel]

end MomentLaw28

namespace Dual

variable {d : ℕ} [NeZero d] {μ : Measure (Space d)} {z : Space d}

omit [NeZero d] in
/-- Exponential control of every fixed power of the squared radius. -/
theorem radiusPower_expBound (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space d,
      (1+r2 x)^m ≤ C*Real.exp ((1/4:ℝ)*r2 x) := by
  let δ : ℝ := 1/(4*((m:ℝ)+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδle : δ ≤ 1 := by
    dsimp [δ]
    rw [div_le_iff₀ (by positivity : 0 < 4*((m:ℝ)+1))]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hδinv : 1 ≤ δ⁻¹ := by
    calc
      1 = δ*δ⁻¹ := (mul_inv_cancel₀ hδ.ne').symm
      _ ≤ 1*δ⁻¹ := mul_le_mul_of_nonneg_right hδle (inv_nonneg.mpr hδ.le)
      _ = δ⁻¹ := by ring
  have hmδ : (m:ℝ)*δ ≤ 1/4 := by
    dsimp [δ]
    rw [one_div]
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  refine ⟨δ⁻¹^m,pow_nonneg (inv_nonneg.mpr hδ.le) m,fun x => ?_⟩
  have hr : 0 ≤ r2 x := r2_nonneg x
  have hbase : 1+r2 x ≤ δ⁻¹*Real.exp (δ*r2 x) := by
    have he := Real.add_one_le_exp (δ*r2 x)
    have hmul := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hδ.le)
    calc
      1+r2 x ≤ δ⁻¹+r2 x := by nlinarith [hδinv]
      _ = δ⁻¹*(δ*r2 x)+δ⁻¹*1 := by field_simp [hδ.ne']; ring
      _ ≤ δ⁻¹*Real.exp (δ*r2 x) := by simpa [mul_add] using hmul
  have hpow : (1+r2 x)^m ≤ δ⁻¹^m*Real.exp (((m:ℝ)*δ)*r2 x) := by
    calc
      (1+r2 x)^m ≤ (δ⁻¹*Real.exp (δ*r2 x))^m :=
        pow_le_pow_left₀ (by positivity) hbase m
      _ = δ⁻¹^m*Real.exp (((m:ℝ)*δ)*r2 x) := by
        rw [mul_pow,← Real.exp_natCast_mul]
        congr 1
        ring
  have hexp : Real.exp (((m:ℝ)*δ)*r2 x) ≤ Real.exp ((1/4:ℝ)*r2 x) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hmδ hr)
  calc
    (1+r2 x)^m ≤ δ⁻¹^m*Real.exp (((m:ℝ)*δ)*r2 x) := hpow
    _ ≤ δ⁻¹^m*Real.exp ((1/4:ℝ)*r2 x) :=
      mul_le_mul_of_nonneg_left hexp (pow_nonneg (inv_nonneg.mpr hδ.le) m)

omit [NeZero d] in
/-- A polynomial and one radial factor are both controlled by the
exponential-square weight. -/
theorem Poly.radius_abs_le_exp {n : ℕ} {f : Space d → ℝ} (hf : Poly n f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space d,
      (1+r2 x)*|f x| ≤ C*Real.exp ((1/4:ℝ)*r2 x) := by
  obtain ⟨A,hA,hAg⟩ := hf.growthBound
  obtain ⟨E,hE,hpow⟩ := radiusPower_expBound (d:=d) (n+1)
  refine ⟨A*E,mul_nonneg hA hE,fun x => ?_⟩
  have hAg' : |f x| ≤ A*(1+r2 x)^n := by simpa [Real.norm_eq_abs] using hAg x
  have hb : 1 ≤ 1+r2 x := by linarith [r2_nonneg x]
  calc
    (1+r2 x)*|f x| ≤ (1+r2 x)*(A*(1+r2 x)^n) :=
      mul_le_mul_of_nonneg_left hAg' (by linarith [r2_nonneg x])
    _ = A*(1+r2 x)^(n+1) := by rw [pow_succ]; ring
    _ ≤ A*(E*Real.exp ((1/4:ℝ)*r2 x)) :=
      mul_le_mul_of_nonneg_left (hpow x) hA
    _ = (A*E)*Real.exp ((1/4:ℝ)*r2 x) := by ring

omit [NeZero d] in
/-- Pointwise convergence of the backward operator on the radial cutoffs. -/
theorem backward_cut_tendsto {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f)
    (M : Fin d → ℝ) (x : Space d) :
    Tendsto (fun N => Velocity.backward M (fun y => cut N y*f y) x) atTop
      (𝓝 (Velocity.backward M f x)) := by
  have hcross (i : Fin d) : Tendsto
      (fun N => M i * (D i (cut N) x * D i f x)) atTop (𝓝 0) := by
    have h := ((D_cut_limit i x).mul_const (D i f x)).const_mul (M i)
    simpa using h
  have hcrossSum : Tendsto
      (fun N => clipCross M N f x) atTop (𝓝 0) := by
    simpa only [clipCross,Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ => hcross i)
  have hmain := (((cut_limit x).const_mul (Velocity.backward M f x)).add
    ((multiplier_limit (x:=x) M).const_mul (f x))).add (hcrossSum.const_mul 2)
  have heq : (fun N => Velocity.backward M (fun y => cut N y*f y) x) =
      (fun N => cut N x * Velocity.backward M f x +
        multiplier M N x * f x + 2 * clipCross M N f x) := by
    funext N
    have h := backward_clip (M:=M) (n:=N) (x:=x) hf
    change Velocity.backward M (fun y => cut N y*f y) x = _
    exact h
  rw [heq]
  simpa [mul_comm] using hmain

omit [NeZero d] in
/-- The cutoff gradient has a bound independent of both cutoff radius and
velocity. -/
theorem cut_gradient_uniform_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (i : Fin d) (x : Space d),
      |D i (cut N) x| ≤ C := by
  obtain ⟨C₁,C₂,hC₁,hC₂,hb₁,hb₂⟩ := Conservation.bump_first_second_bounds
  refine ⟨12*C₁,by positivity,fun N i x => ?_⟩
  have hr : 0 ≤ r2 x := r2_nonneg x
  have hden : 0 < 1+r2 x := by linarith
  have hsqrt : (Real.sqrt (r2 x))^2 = r2 x := Real.sq_sqrt hr
  have hroot : 1+Real.sqrt (r2 x) ≤ 2*(1+r2 x) := by
    nlinarith [sq_nonneg (Real.sqrt (r2 x)-(1/4:ℝ)),hsqrt]
  have hweighted := Conservation.cut_gradient_weighted C₁ hC₁ hb₁ N x i
  have hscaled : (1+r2 x)*|D i (cut N) x| ≤ (1+r2 x)*(12*C₁) := by
    calc
      (1+r2 x)*|D i (cut N) x| ≤ 6*C₁*(1+Real.sqrt (r2 x)) := hweighted
      _ ≤ 6*C₁*(2*(1+r2 x)) :=
        mul_le_mul_of_nonneg_left hroot (by positivity)
      _ = (1+r2 x)*(12*C₁) := by ring
  exact le_of_mul_le_mul_left hscaled hden

omit [NeZero d] in
/-- The backward generator applied to a cutoff polynomial has a uniform
exponential-square bound, provided the Maxwell coefficients stay in the
allowed simplex and are bounded by two. -/
theorem Poly.cut_backward_exp_bound {n : ℕ} {f : Space d → ℝ} (hf : Poly n f)
    :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N x,
      ∀ (M : Fin d → ℝ), (∀ i, |M i| ≤ 2) → Allowed M →
        |Velocity.backward M (fun y => cut N y*f y) x| ≤
          K*Real.exp ((1/4:ℝ)*r2 x) := by
  obtain ⟨A0,hA0,hRad0⟩ := hf.radius_abs_le_exp
  choose A1 hA1 hRad1 using fun i : Fin d => (hf.dx i).radius_abs_le_exp
  choose A2 hA2 hRad2 using fun i : Fin d => ((hf.dx i).dx i).radius_abs_le_exp
  have hbackPoly : Poly n (Velocity.backward 0 f) := hf.backward 0
  obtain ⟨Ab,hAb,hRadb⟩ := hbackPoly.radius_abs_le_exp
  obtain ⟨Ccut,hCcut,hcutD⟩ := cut_gradient_uniform_bound (d:=d)
  obtain ⟨Cm,hCm⟩ := multiplier_bound d
  have hCm0 : 0 ≤ Cm := by
    have hone : ∑ i : Fin d, (1:ℝ) = (d:ℝ) := by simp
    have h := hCm (fun _ : Fin d => (1:ℝ)) (by intro i; norm_num) hone 0 (0:Space d)
    exact (abs_nonneg _).trans h
  let Kb : ℝ := 2*(∑ i, A2 i)+Ab
  let Kc : ℝ := ∑ i, 2*(Ccut*A1 i)
  let K : ℝ := Kb + Cm*A0 + 2*Kc
  have hA2 (i : Fin d) : 0 ≤ A2 i := hA2 i
  have hA1 (i : Fin d) : 0 ≤ A1 i := hA1 i
  have hKb : 0 ≤ Kb := by
    dsimp [Kb]
    exact add_nonneg (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ => hA2 i)) hAb
  have hKc : 0 ≤ Kc := by
    dsimp [Kc]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (by norm_num)
      (mul_nonneg hCcut (hA1 i))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hback (M : Fin d → ℝ) (hM : ∀ i, |M i| ≤ 2) (x : Space d) :
      |Velocity.backward M f x| ≤ Kb*Real.exp ((1/4:ℝ)*r2 x) := by
    let E : ℝ := Real.exp ((1/4:ℝ)*r2 x)
    have hrad2 (i : Fin d) : |D i (D i f) x| ≤ A2 i*E := by
      have hbase : 1 ≤ 1+r2 x := by linarith [r2_nonneg x]
      calc
        |D i (D i f) x| = 1*|D i (D i f) x| := by ring
        _ ≤ (1+r2 x)*|D i (D i f) x| :=
          mul_le_mul_of_nonneg_right hbase (abs_nonneg _)
        _ ≤ A2 i*E := by simpa [E] using hRad2 i x
    have hradb : |Velocity.backward 0 f x| ≤ Ab*E := by
      have hbase : 1 ≤ 1+r2 x := by linarith [r2_nonneg x]
      calc
        |Velocity.backward 0 f x| = 1*|Velocity.backward 0 f x| := by ring
        _ ≤ (1+r2 x)*|Velocity.backward 0 f x| :=
          mul_le_mul_of_nonneg_right hbase (abs_nonneg _)
        _ ≤ Ab*E := by simpa [E] using hRadb x
    have hterm (i : Fin d) :
        |M i * D i (D i f) x| ≤ 2*(A2 i*E) := by
      rw [abs_mul]
      exact mul_le_mul (hM i) (hrad2 i) (abs_nonneg _) (by positivity)
    have hsum :
        |∑ i, M i * D i (D i f) x| ≤ (2*(∑ i, A2 i))*E := by
      calc
        |∑ i, M i * D i (D i f) x| ≤
            ∑ i, |M i * D i (D i f) x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, 2*(A2 i*E) := Finset.sum_le_sum fun i hi => hterm i
        _ = (2*(∑ i, A2 i))*E := by
          calc
            ∑ i, 2*(A2 i*E) = ∑ i, (2*A2 i)*E := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
            _ = (∑ i, 2*A2 i)*E := by rw [Finset.sum_mul]
            _ = (2*(∑ i, A2 i))*E := by rw [Finset.mul_sum]
    have hdecomp : Velocity.backward M f x =
        (∑ i, M i * D i (D i f) x)+Velocity.backward 0 f x :=
      backward_decompose (M:=M) (x:=x) f
    calc
      |Velocity.backward M f x| =
          |(∑ i, M i * D i (D i f) x)+Velocity.backward 0 f x| := by rw [hdecomp]
      _ ≤ |∑ i, M i * D i (D i f) x|+|Velocity.backward 0 f x| := abs_add_le _ _
      _ ≤ (2*(∑ i, A2 i))*E+Ab*E := add_le_add hsum hradb
      _ = Kb*E := by dsimp [Kb]; ring
  refine ⟨K,hK,fun N x M hM hAllowed => ?_⟩
  let E : ℝ := Real.exp ((1/4:ℝ)*r2 x)
  have hbase : 1 ≤ 1+r2 x := by linarith [r2_nonneg x]
  have hcut0 : 0 ≤ cut N x := bump.nonneg' _
  have hcut1 : cut N x ≤ 1 := bump.le_one
  have hcutabs : |cut N x| ≤ 1 := by rw [abs_of_nonneg hcut0]; exact hcut1
  have hf0 : |f x| ≤ A0*E := by
    have h := hRad0 x
    have hmul : |f x| ≤ (1+r2 x)*|f x| := by
      calc
        |f x| = 1*|f x| := by ring
        _ ≤ (1+r2 x)*|f x| := mul_le_mul_of_nonneg_right hbase (abs_nonneg _)
    exact hmul.trans (by simpa [E] using h)
  have hfp (i : Fin d) : |D i f x| ≤ A1 i*E := by
    have h := hRad1 i x
    have hmul : |D i f x| ≤ (1+r2 x)*|D i f x| := by
      calc
        |D i f x| = 1*|D i f x| := by ring
        _ ≤ (1+r2 x)*|D i f x| := mul_le_mul_of_nonneg_right hbase (abs_nonneg _)
    exact hmul.trans (by simpa [E] using h)
  have hmult : |multiplier M N x| ≤ Cm := hCm M hAllowed.nonneg hAllowed.trace N x
  have hbackcut : |Velocity.backward M f x| ≤ Kb*E := by
    simpa [E] using hback M hM x
  have hcrossTerm (i : Fin d) :
      |M i*(D i (cut N) x*D i f x)| ≤ 2*(Ccut*(A1 i*E)) := by
    have hprod : ‖D i (cut N) x‖*‖D i f x‖ ≤ Ccut*(A1 i*E) := by
      rw [Real.norm_eq_abs,Real.norm_eq_abs]
      exact mul_le_mul (hcutD N i x) (hfp i) (abs_nonneg _)
        hCcut
    have hmnorm : ‖M i‖ ≤ 2 := by simpa [Real.norm_eq_abs] using hM i
    change ‖M i*(D i (cut N) x*D i f x)‖ ≤ 2*(Ccut*(A1 i*E))
    calc
      ‖M i*(D i (cut N) x*D i f x)‖ =
          ‖M i‖*(‖D i (cut N) x‖*‖D i f x‖) := by simp only [norm_mul]
      _ ≤ ‖M i‖*(Ccut*(A1 i*E)) :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ ≤ 2*(Ccut*(A1 i*E)) :=
        mul_le_mul_of_nonneg_right hmnorm
          (mul_nonneg hCcut (mul_nonneg (hA1 i) (Real.exp_pos _).le))
  have hcross : |clipCross M N f x| ≤ Kc*E := by
    calc
      |clipCross M N f x| ≤
          ∑ i, |M i*(D i (cut N) x*D i f x)| := by
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, 2*(Ccut*(A1 i*E)) := Finset.sum_le_sum fun i hi => hcrossTerm i
      _ = Kc*E := by
        dsimp [Kc]
        calc
          ∑ i, 2*(Ccut*(A1 i*E)) = ∑ i, (2*(Ccut*A1 i))*E := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
          _ = (∑ i, 2*(Ccut*A1 i))*E := by rw [Finset.sum_mul]
  have hrepr := backward_clip (M:=M) (n:=N) (x:=x) hf.smooth
  calc
    |Velocity.backward M (fun y => cut N y*f y) x| =
        |cut N x*Velocity.backward M f x+multiplier M N x*f x+
          2*clipCross M N f x| := by
            change |Velocity.backward M (clip N f) x| = _
            rw [hrepr]
    _ ≤ |cut N x*Velocity.backward M f x|+|multiplier M N x*f x|+
          |2*clipCross M N f x| := by
            calc
              _ ≤ |(cut N x*Velocity.backward M f x+multiplier M N x*f x)|+
                    |2*clipCross M N f x| := abs_add_le _ _
              _ ≤ |2*clipCross M N f x|+
                    (|cut N x*Velocity.backward M f x|+|multiplier M N x*f x|) := by
                nlinarith [abs_add_le (cut N x*Velocity.backward M f x)
                  (multiplier M N x*f x)]
              _ = |cut N x*Velocity.backward M f x|+
                    |multiplier M N x*f x|+|2*clipCross M N f x| := by ring
    _ ≤ Kb*E+Cm*(A0*E)+2*(Kc*E) := by
      apply add_le_add
      · exact add_le_add
          (calc
            |cut N x*Velocity.backward M f x| =
                (|cut N x|)*(|Velocity.backward M f x|) := abs_mul _ _
            _ ≤ 1*(Kb*E) := mul_le_mul hcutabs hbackcut (abs_nonneg _) (by positivity)
            _ = Kb*E := by ring)
          (calc
            |multiplier M N x*f x| = (|multiplier M N x|)*(|f x|) := abs_mul _ _
            _ ≤ Cm*(A0*E) := mul_le_mul hmult hf0 (abs_nonneg _) (by positivity))
      · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
        exact mul_le_mul_of_nonneg_left hcross (by norm_num)
    _ = K*E := by dsimp [K,E]; ring

/-- Continuity of the generator pairing follows from its finite polynomial
decomposition and continuity of the prescribed coefficients. -/
theorem Poly.tagLaw_backward_pairing_continuous {n : ℕ} {f : Space d → ℝ}
    (hf : Poly n f) (hd : 2 ≤ d) (hμ : Standard μ) :
    ContinuousOn (fun t => pairing (tagLaw μ z 1 t)
      (Velocity.backward (prescribed μ t) f)) (Ici (0:ℝ)) := by
  have hbase {m : ℕ} {g : Space d → ℝ} (hg : Poly m g) :
      ContinuousOn (fun t => pairing (tagLaw μ z 1 t) g) (Ici (0:ℝ)) :=
    hg.tagLaw_pairing_continuous hd hμ
  have h2 (i j : Fin d) : Poly n (D i (D j f)) := (hf.dx j).dx i
  have h0 : Poly n (Velocity.backward 0 f) := hf.backward 0
  have hR : ContinuousOn
      (fun t => ∑ i, prescribed μ t i *
        pairing (tagLaw μ z 1 t) (D i (D i f))) (Ici (0:ℝ)) := by
    apply continuousOn_finsetSum Finset.univ
    intro i hi
    exact (prescribed_cont μ i).continuousOn.mul (hbase (h2 i i))
  have hZ : ContinuousOn
      (fun t => pairing (tagLaw μ z 1 t) (Velocity.backward 0 f)) (Ici (0:ℝ)) :=
    hbase h0
  have hEq (t : ℝ) (ht : 0 ≤ t) : pairing (tagLaw μ z 1 t)
      (Velocity.backward (prescribed μ t) f) =
        (∑ i, prescribed μ t i *
          pairing (tagLaw μ z 1 t) (D i (D i f))) +
          pairing (tagLaw μ z 1 t) (Velocity.backward 0 f) := by
    let ν := tagLaw μ z 1 t
    have hi (i : Fin d) : Integrable
        (fun x => prescribed μ t i * D i (D i f) x) ν :=
      ((h2 i i).tagLaw_integrable hd hμ ht).const_mul _
    have h0i : Integrable (Velocity.backward 0 f) ν :=
      h0.tagLaw_integrable hd hμ ht
    have hsum : Integrable (fun x => ∑ i, prescribed μ t i * D i (D i f) x) ν :=
      integrable_finsetSum _ (fun i _ => hi i)
    calc
      pairing ν (Velocity.backward (prescribed μ t) f) =
          ∫ x, (∑ i, prescribed μ t i * D i (D i f) x) +
            Velocity.backward 0 f x ∂ν := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => backward_decompose (M:=prescribed μ t) (x:=x) f
      _ = (∫ x, ∑ i, prescribed μ t i * D i (D i f) x ∂ν) +
            ∫ x, Velocity.backward 0 f x ∂ν := integral_add hsum h0i
      _ = (∑ i, ∫ x, prescribed μ t i * D i (D i f) x ∂ν) +
            ∫ x, Velocity.backward 0 f x ∂ν := by
        rw [integral_finsetSum Finset.univ (fun i _ => hi i)]
      _ = (∑ i, prescribed μ t i * ∫ x, D i (D i f) x ∂ν) +
            ∫ x, Velocity.backward 0 f x ∂ν := by
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        rw [integral_const_mul]
  refine hR.add hZ |>.congr ?_
  intro t ht
  exact hEq t (by simpa using ht)

end Dual
end
end Landau.Sharp
