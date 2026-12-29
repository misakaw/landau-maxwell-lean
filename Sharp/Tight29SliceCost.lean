module
public import Sharp.SourceSlice
public import Sharp.CostWitness

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.style.haveILetI false

private theorem tight29_rate_algebra {d q F J S R V : ℝ}
    (hd : 0 < d) (hq : 0 < q)
    (h : ((-2*F)*(-F)-F^2)/d-(J+S)/(2*q^2) ≤
      F+R-(2*q-1)/q*(J/q)-V/2) :
    V/2+(F-d)+(F-d)^2/d ≤
      R+S/(2*q^2)-(4*q-3)*J/(2*q^2) := by
  have hd0 : d ≠ 0 := ne_of_gt hd
  have hq0 : q ≠ 0 := ne_of_gt hq
  have heq : V/2+(F-d)+(F-d)^2/d-
      (R+S/(2*q^2)-(4*q-3)*J/(2*q^2)) =
      F^2/d-(J+S)/(2*q^2)-
        (F+R-(2*q-1)/q*(J/q)-V/2) := by
    field_simp [hd0,hq0]
    ring
  have hdiff : V/2+(F-d)+(F-d)^2/d-
      (R+S/(2*q^2)-(4*q-3)*J/(2*q^2)) ≤ 0 := by
    rw [heq]
    have hF : (-2*F)*(-F)-F^2=F^2 := by ring
    rw [hF] at h
    exact sub_nonpos.mpr h
  exact (sub_nonpos).mp hdiff

theorem regular_rate_tight {d : ℕ} {u : Space d → ℝ} {M : Space d} {q : ℝ}
    [IsProbabilityMeasure (law u)] (hd : 2 ≤ d) (h : Regular u)
    (hq : q=(d:ℝ)-1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : ∀ i, 0 < M i) (hm : ∀ i, a ≤ M i) (hM : ∀ i, M i ≤ a+b) :
    phi u M q/2+production u M q+production u M q^2/(d:ℝ) ≤
      3*((d:ℝ)/q)*(∑ i, (1-M i)*info u i)+
        q*b*(∑ i, info u i)/(2*q^2)-
        (4*q-3)*Rotation.vMean u/(2*q^2) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0:ℝ) < d := by linarith
  have hqpos : 0 < q := by linarith
  let F := fisher u M q
  apply tight29_rate_algebra hdpos hqpos
  have hl := ((((mean_trace M q h).scale (-2*F)).sub
    (Mean.const (μ := law u) (F^2))).div (d:ℝ)).sub
    (((mean_area_score h).add ((mean_dot_score h).scale (q*b))).div (2*q^2))
  refine hl.le_of_le (rate_identity M q h hqpos hq) fun y => ?_
  have ht := fullMatrix_trace (show 0 < d by omega) M y (gradientOf u y)
    (hessMatrix u y) (hess_symm y h.smooth) hqpos (mul_nonneg hqpos.le hb)
    hp (fun z => diffusion_form M y z hqpos ha hb hm hM)
  refine le_trans (sub_le_sub_right ?_ _) ht
  apply div_le_div_of_nonneg_right _ hdpos.le
  change -2*F*(fisherMatrix u M q y).trace-F^2 ≤
    (fisherMatrix u M q y).trace^2
  linarith only [sq_nonneg (F+(fisherMatrix u M q y).trace)]

theorem tight29_sliceCost_bound {d : ℕ} {ν : Curve d} (hd : 4 ≤ d)
    (hv : MomentFlow ν) {t : ℝ} (ht : 0 < t) (n₀ : ℕ)
    (hr : Regular (flowLog ν (regR n₀) (regS n₀) t))
    {k L : ℝ} (_hk0 : 0 ≤ k) (_hk1 : k ≤ 1)
    (hval : (d:ℝ)+k ≤ sliceValue ν n₀ t)
    (hinfo : ∀ i, info (flowLog ν (regR n₀) (regS n₀) t) i ≤ L) :
    sliceCost ν n₀ t ≤
      (1+1/order d)*Real.exp (-4*(1/order d)*t)*(scale t)^2*
        ((3+(1/order d)*thermalFactor d t/2)*(1+1/order d)*L-
          (5/2)*((1+1/order d)+(1/order d)*k*Real.exp (-2*t))/scale t)/
        (1+(1/order d)*thermalFactor d t) := by
  let U := flowLog ν (regR n₀) (regS n₀)
  let M := flowCoeff ν (regR n₀) (regS n₀)
  let q := order d
  let j := 1/q
  let nn := 1+j
  let R := thermalFactor d t
  let s := scale t
  let u := Real.exp (-2*t)
  let g := Real.exp (2*t)-1
  let T := sourceTemperature ν n₀
  let r := regR n₀
  let z := regS n₀
  have hd' : 2 ≤ d := by omega
  have hdpos : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0<d)
  have hq : 0 < q := order_pos hd'
  have hqeq : q=(d:ℝ)-1 := rfl
  have hqd : q+1=(d:ℝ) := by rw [hqeq]; ring
  have hj : 0 < j := by dsimp [j]; positivity
  have hjle : j ≤ 1/3 := by
    dsimp [j,q]
    apply (div_le_iff₀ (order_pos hd')).2
    have hdreal : (4:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
    have horder : (3:ℝ) ≤ order d := by unfold order; linarith
    linarith
  have hnn : nn = (d:ℝ)/q := by
    calc
      nn = (q+1)/q := by dsimp [nn,j]; field_simp [hq.ne']
      _ = (d:ℝ)/q := by rw [hqd]
  have hdj : j*(d:ℝ)=nn := by
    calc
      j*(d:ℝ) = (d:ℝ)/q := by dsimp [j]; ring
      _ = nn := hnn.symm
  have hR0 : 0 ≤ R := (thermalFactor_pos d t).le
  have hR1 : R ≤ 1 := thermalFactor_le hd' (le_of_lt ht)
  have hs : s = 1-u := by rfl
  have hu : 0 < u := Real.exp_pos _
  have hspos : 0 < s := (scale_range ht).1
  have hg : 0 < g := by
    dsimp [g]
    exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  have hgu : g*u=s := by
    dsimp [g,u,s,scale]
    have he : Real.exp (2*t)*Real.exp (-2*t)=1 := by
      rw [← Real.exp_add,show 2*t+(-2*t)=0 by ring,Real.exp_zero]
    calc
      (Real.exp (2*t)-1)*Real.exp (-2*t) =
          Real.exp (2*t)*Real.exp (-2*t)-Real.exp (-2*t) := by ring
      _=1-Real.exp (-2*t) := by rw [he]
  have hsu : s+u=1 := by linarith [hs]
  have hRexp : R=u^2*Real.exp (-4*j*t) := by
    have hrate : relaxationRate d=4+4*j := by
      have hmul : q*relaxationRate d=4*(d:ℝ) := by
        dsimp [q]
        unfold relaxationRate
        field_simp [hq.ne']
        simpa [q] using (div_self hq.ne' : q/q=1)
      rw [← hqd] at hmul
      have hmul' : relaxationRate d*q=4*(q+1) := by
        calc
          relaxationRate d*q=q*relaxationRate d := mul_comm _ _
          _=4*(q+1) := hmul
      have hrate' : relaxationRate d=4*(q+1)/q :=
        (eq_div_iff hq.ne').2 hmul'
      rw [hrate']
      dsimp [j]
      field_simp [hq.ne']
    change Real.exp (-(relaxationRate d)*t)=u^2*Real.exp (-4*j*t)
    rw [hrate]
    rw [show -(4+4*j)*t=(-4*t)+(-4*j*t) by ring,
      Real.exp_add]
    have hu2 : Real.exp (-2*t)^2=Real.exp (-4*t) := by
      calc
        Real.exp (-2*t)^2=Real.exp (-2*t)*Real.exp (-2*t) := by ring
        _=Real.exp ((-2*t)+(-2*t)) := by rw [Real.exp_add]
        _=Real.exp (-4*t) := by congr 1; ring
    rw [hu2]
  have hRj : 0 ≤ j*R := mul_nonneg hj.le hR0
  have hden : 0 < 1+j*R := by positivity
  obtain ⟨hT,hTsum,hIlower,_⟩ := physical_signed_source hd' hv ht.le n₀ hr
  have hMformula (i : Fin d) :
      M t i=1+R*(1-T i)/q := by
    change r^2*diffusivity (ν t) i+z=_
    rw [hv.prescribed_eq ht.le]
    unfold prescribed diffusivity T sourceTemperature thermalFactor
    have hres : Rescaling r z := rescaling_reg n₀
    have horder : order d=q := rfl
    rw [horder]
    have hdq : (d:ℝ)=q+1 := hqd.symm
    dsimp [R,thermalFactor]
    rw [hdq]
    field_simp [hq.ne']
    linear_combination (q+Real.exp (-(relaxationRate d*t)))*hres.2.2
  have hmass : ∑ i : Fin d, T i=(d:ℝ) := hTsum
  have hTI : (∑ i : Fin d, T i*info (U t) i) ≤ (d:ℝ)*L := by
    calc
      (∑ i : Fin d, T i*info (U t) i) ≤ ∑ i, T i*L :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hinfo i) (hT i)
      _=(∑ i : Fin d,T i)*L := by rw [Finset.sum_mul]
      _=(d:ℝ)*L := by rw [hmass]
  have hMlo (i : Fin d) : 1-R ≤ M t i := by
    rw [hMformula]
    have hTle : T i ≤ (d:ℝ) := by
      have h := Finset.single_le_sum (f := T) (fun j _ => hT j)
        (Finset.mem_univ i)
      rw [hmass] at h
      nlinarith [hT i]
    have hcoef : 0 ≤ 1-T i+q := by
      have hqeq : q=(d:ℝ)-1 := rfl
      rw [hqeq]
      linarith
    have hmul : 0 ≤ R*(1-T i+q)/q :=
      div_nonneg (mul_nonneg hR0 hcoef) hq.le
    have heq : 1+R*(1-T i)/q=(1-R)+R*(1-T i+q)/q := by
      field_simp [hq.ne']
      ring
    rw [heq]
    exact le_add_of_nonneg_right hmul
  have hMhi (i : Fin d) : M t i ≤ 1-R+((d:ℝ)/q)*R := by
    have hTi : 0 ≤ T i := hT i
    have hdq : (d:ℝ)=q+1 := hqd.symm
    have hid : (d:ℝ)/q=1+1/q := by rw [hdq]; field_simp [hq.ne']
    have hmul : 0 ≤ R*T i/q := div_nonneg (mul_nonneg hR0 hTi) hq.le
    have hrewrite : 1+R*(1-T i)/q=1+R/q-R*T i/q := by
      field_simp [hq.ne']
      ring
    calc
      M t i=1+R*(1-T i)/q := hMformula i
      _≤1+R/q := by rw [hrewrite]; linarith
      _=1-R+((d:ℝ)/q)*R := by rw [hid]; ring
  have hμt : Standard (ν t) := hv.normal t ht.le
  have huProb : IsProbabilityMeasure (law (U t)) := by
    have hmixed := hμt.mixed_standard (regR n₀) (rescaling_reg n₀)
    exact hmixed.prob
  haveI : IsProbabilityMeasure (law (U t)) := huProb
  have hMpos (i : Fin d) : 0 < M t i := by
    change 0 < r^2*diffusivity (ν t) i+z
    rw [hv.prescribed_eq ht.le]
    have hμ0 : Standard (ν 0) := hv.normal 0 le_rfl
    have hp0 : 0 < prescribed (ν 0) t i := prescribed_strict hd' hμ0 ht i
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg r) hp0.le)
      (rescaling_reg n₀).2.1
  -- The matrix estimate keeps the angular variance term.
  have hrate := regular_rate_tight (M:=M t) (q:=q) hd' hr rfl
    (a:=1-R) (b:=((d:ℝ)/q)*R)
    (sub_nonneg.mpr hR1) (mul_nonneg (by positivity) hR0)
    hMpos hMlo hMhi
  have hsourceCoeff :
      3*((d:ℝ)/q)*(∑ i, (1-M t i)*info (U t) i)+
        q*(((d:ℝ)/q)*R)*(∑ i,info (U t) i)/(2*q^2)=
      ((d:ℝ)/q)*R/q*(∑ i, (3*T i-5/2)*info (U t) i) := by
    calc
      _ = ∑ i, (3*((d:ℝ)/q)*(1-M t i)*info (U t) i+
          q*(((d:ℝ)/q)*R)/(2*q^2)*info (U t) i) := by
            calc
              _ = (∑ i, (1-M t i)*info (U t) i)*(3*((d:ℝ)/q))+
                  (∑ i, info (U t) i)*(q*(((d:ℝ)/q)*R)/(2*q^2)) := by ring
              _ = (∑ i, (1-M t i)*info (U t) i*(3*((d:ℝ)/q)))+
                  (∑ i, info (U t) i*(q*(((d:ℝ)/q)*R)/(2*q^2))) := by
                    rw [Finset.sum_mul, Finset.sum_mul]
              _ = ∑ i, ((1-M t i)*info (U t) i*(3*((d:ℝ)/q))+
                    info (U t) i*(q*(((d:ℝ)/q)*R)/(2*q^2))) := by
                    rw [Finset.sum_add_distrib]
              _ = ∑ i, (3*((d:ℝ)/q)*(1-M t i)*info (U t) i+
                    q*(((d:ℝ)/q)*R)/(2*q^2)*info (U t) i) := by
                    apply Finset.sum_congr rfl
                    intro i hi
                    ring
      _ = ∑ i, (((d:ℝ)/q)*R/q*(3*T i-5/2)*info (U t) i) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hMformula i]
            field_simp [hq.ne']
            ring
      _ = ((d:ℝ)/q)*R/q*(∑ i, (3*T i-5/2)*info (U t) i) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            ring
  have hJ : Rotation.vMean (U t)/q=
      (along M U t+(d:ℝ)-∑ i, M t i*info (U t) i) := by
    dsimp [Landau.Velocity.along,Landau.Velocity.production,
      Landau.Velocity.fisher,M,U,q]
    ring
  have hJ0 : 0 ≤ Rotation.vMean (U t) := by
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      energy_nonneg _ _) (by norm_num)
  have hjq0 : 0 ≤ Rotation.vMean (U t)/q := div_nonneg hJ0 hq.le
  have hrate' :
      phi (U t) (M t) q/2+production (U t) (M t) q+
          production (U t) (M t) q^2/(d:ℝ) ≤
        ((d:ℝ)/q)*R/q*(∑ i, (3*T i-5/2)*info (U t) i)-
          (2-(3/2)*j)*(along M U t+(d:ℝ)-∑ i,M t i*info (U t) i) := by
    have hc : (4*q-3)*Rotation.vMean (U t)/(2*q^2)=
        (2-(3/2)*j)*(Rotation.vMean (U t)/q) := by
      dsimp [j]
      field_simp [hq.ne']
      ring
    rw [hsourceCoeff, hc, hJ] at hrate
    exact hrate
  have ha : (5/2)*nn*j*R/(1+j*R) ≤ 2-(3/2)*j := by
    have hnum : 0 ≤ (5/2)*nn*j*R/(1+j*R) := div_nonneg (by positivity) hden.le
    have hbound : (5/2)*nn*j*R/(1+j*R) ≤ (5/2)*nn*j := by
      have hdenle : 1 ≤ 1+j*R := by linarith [hRj]
      rw [div_le_iff₀ hden]
      have hfactor : 0 ≤ (5/2)*nn*j := by positivity
      have hmul := mul_le_mul_of_nonneg_left hdenle hfactor
      nlinarith [hRj]
    have hnj : nn*j ≤ 4/9 := by
      dsimp [nn]
      have hsq : j^2 ≤ (1/3:ℝ)^2 := by nlinarith [sq_nonneg (j-1/3)]
      nlinarith [hsq]
    nlinarith [hbound,hnj,hjle]
  let aa := (5/2)*nn*j*R/(1+j*R)
  have hcorrect :
      ((d:ℝ)/q)*R/q*(∑ i, (3*T i-5/2)*info (U t) i)-
        (2-(3/2)*j)*(along M U t+(d:ℝ)-∑ i,M t i*info (U t) i) ≤
      ((d:ℝ)/q)*R/q*(∑ i, (3*T i-5/2)*info (U t) i)-
        aa*(along M U t+(d:ℝ)-∑ i,M t i*info (U t) i) := by
    have hmul := mul_le_mul_of_nonneg_right ha hjq0
    rw [← hJ]
    dsimp [aa]
    linarith [hmul]
  have hF : j*(along M U t+(d:ℝ)) ≥ (nn+j*k*u)/s := by
    have hval' : g*along M U t ≥ (d:ℝ)+k := by
      dsimp [g] at hval ⊢
      simpa [sliceValue,U,M] using hval
    have hY : (d:ℝ)+k ≤ g*along M U t := hval'
    have hdiv : ((d:ℝ)+k)/g ≤ along M U t := by
      apply (div_le_iff₀ hg).2
      nlinarith [hY]
    have hdj : j*(d:ℝ)=nn := by
      dsimp [j,nn]
      field_simp
      rw [hqd]
    have hgu' : g=s/u := by
      apply (eq_div_iff (ne_of_gt hu)).2
      nlinarith [hgu]
    have hformula : j*((d:ℝ)+k)/g+j*(d:ℝ)=(nn+j*k*u)/s := by
      rw [hgu',hdj]
      field_simp [ne_of_gt hspos,ne_of_gt hu]
      nlinarith [hsu]
    have hleft : j*((d:ℝ)+k)/g+j*(d:ℝ) ≤ j*(along M U t+(d:ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hdiv hj.le
      have hmul' : j*((d:ℝ)+k)/g ≤ j*along M U t := by
        convert hmul using 1; ring
      calc
        _ = j*((d:ℝ)+k)/g+j*(d:ℝ) := by ring
        _ ≤ j*along M U t+j*(d:ℝ) := by nlinarith [hmul']
        _ = _ := by ring
    rw [← hformula]
    exact hleft
  have hsumM :
      ∑ i, M t i*info (U t) i =
        (1+j*R)*(∑ i,info (U t) i)-j*R*(∑ i,T i*info (U t) i) := by
    calc
      _ = ∑ i, ((1+j*R)*info (U t) i-j*R*(T i*info (U t) i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hMformula i]
        ring
      _ = (∑ i,(1+j*R)*info (U t) i)-(∑ i,j*R*(T i*info (U t) i)) := by
        simp_rw [sub_eq_add_neg]
        rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
      _ = _ := by rw [← Finset.mul_sum,← Finset.mul_sum]
  have hsourceDecomp :
      (∑ i,(3*T i-5/2)*info (U t) i) =
        3*(∑ i,T i*info (U t) i)-(5/2)*(∑ i,info (U t) i) := by
    calc
      _ = ∑ i, (3*T i*info (U t) i-(5/2)*info (U t) i) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = (∑ i,3*T i*info (U t) i)-(∑ i,(5/2)*info (U t) i) := by
        simp only [Finset.sum_sub_distrib]
      _ = _ := by
        have hleft : (∑ i : Fin d, 3*T i*info (U t) i)=
            3*(∑ i,T i*info (U t) i) := by
          calc
            _ = ∑ i,3*(T i*info (U t) i) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
            _ = _ := by rw [Finset.mul_sum]
        rw [hleft,← Finset.mul_sum]
  have hcombined :
      ((d:ℝ)/q)*R/q*(∑ i,(3*T i-5/2)*info (U t) i)-
        aa*(along M U t+(d:ℝ)-∑ i,M t i*info (U t) i) =
      (nn*j*R*(3+j*R/2)/(1+j*R))*(∑ i,T i*info (U t) i)-
        aa*(along M U t+(d:ℝ)) := by
    rw [hsumM,hsourceDecomp]
    dsimp [aa]
    rw [← hnn]
    dsimp [j]
    have hden0 : 1+j*R ≠ 0 := ne_of_gt hden
    field_simp [hden0,hq.ne']
    ring
  have hcoefpos : 0 ≤ nn*j*R*(3+j*R/2)/(1+j*R) := by positivity
  have hsumBound :
      (nn*j*R*(3+j*R/2)/(1+j*R))*(∑ i,T i*info (U t) i)-
        aa*(along M U t+(d:ℝ)) ≤
      nn*R/(1+j*R)*((3+j*R/2)*nn*L-
        (5/2)*(nn+j*k*u)/s) := by
    have hfirst := mul_le_mul_of_nonneg_left hTI hcoefpos
    have hbound :
        (nn*j*R*(3+j*R/2)/(1+j*R))*((d:ℝ)*L) =
          nn*R/(1+j*R)*((3+j*R/2)*nn*L) := by
      calc
        _ = nn*R/(1+j*R)*((3+j*R/2)*(j*(d:ℝ))*L) := by
          field_simp [hden.ne']
        _ = _ := by rw [hdj]
    have hneg := mul_le_mul_of_nonneg_left hF (by positivity : (0:ℝ)≤(5/2)*nn*R/(1+j*R))
    dsimp [aa] at hneg ⊢
    calc
      _ ≤ (nn*j*R*(3+j*R/2)/(1+j*R))*((d:ℝ)*L)-
          (5/2)*nn*R/(1+j*R)*((nn+j*k*u)/s) := by
            exact sub_le_sub hfirst (hneg.trans_eq (by ring))
      _ = _ := by rw [hbound]; ring
  have hsourceFinal :
      phi (U t) (M t) q/2+production (U t) (M t) q+
        production (U t) (M t) q^2/(d:ℝ) ≤
      nn*R/(1+j*R)*((3+j*R/2)*nn*L-
        (5/2)*(nn+j*k*u)/s) := by
    exact (hrate'.trans (hcorrect.trans_eq hcombined)).trans hsumBound
  have hcosteq : sliceCost ν n₀ t =
      g^2*(phi (U t) (M t) q/2+production (U t) (M t) q+
        production (U t) (M t) q^2/(d:ℝ)) := by
    change 2*g*production (U t) (M t) q+
      g^2*(production (U t) (M t) q+phi (U t) (M t) q/2)+
      (g*production (U t) (M t) q-(d:ℝ))^2/(d:ℝ)-(d:ℝ) = _
    field_simp [show (d:ℝ)≠0 by exact ne_of_gt hdpos]; ring
  have hcost := mul_le_mul_of_nonneg_left hsourceFinal (sq_nonneg g)
  rw [hcosteq]
  calc
    g^2*(phi (U t) (M t) q/2+production (U t) (M t) q+
        production (U t) (M t) q^2/(d:ℝ)) ≤
      g^2*(nn*R/(1+j*R)*((3+j*R/2)*nn*L-
        (5/2)*(nn+j*k*u)/s)) := hcost
    _ = nn*Real.exp (-4*j*t)*s^2*((3+j*R/2)*nn*L-
        (5/2)*(nn+j*k*u)/s)/(1+j*R) := by
      rw [hRexp]
      rw [← hgu]
      field_simp [hden.ne']
    _ = _ := by rfl

end
#print axioms tight29_sliceCost_bound
end Landau.Sharp
