module

public import Sharp.Continuation

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The scalar change of clock. If y obeys the physical-time rate, then its
scaled value V(s) obeys the corresponding s-clock inequality. -/
theorem scale_rate_algebra {s u E y yd v vd d A : ℝ}
    (hs : s = u*E) (hv : v = E*y)
    (hchain : 2*u*vd = 2*(E+1)*y+E*yd)
    (hd : 0 < d)
    (hrate : yd/2+y+y^2/d ≤ A) :
    s*vd ≤ v-v^2/d+E^2*A := by
  have hscaled := mul_le_mul_of_nonneg_left hrate (sq_nonneg E)
  have hchain' : 2*s*vd = 2*E*y+2*E^2*y+E^2*yd := by
    calc
      2*s*vd = E*(2*u*vd) := by rw [hs]; ring
      _ = E*(2*(E+1)*y+E*yd) := by rw [hchain]
      _ = 2*E*y+2*E^2*y+E^2*yd := by ring
  have hscaled' : E^2*yd+2*E^2*y+2*E^2*y^2/d ≤ 2*E^2*A := by
    have heq : E^2*(yd/2+y+y^2/d) =
        E^2*yd/2+E^2*y+E^2*y^2/d := by ring
    rw [heq] at hscaled
    have hscaled2 := mul_le_mul_of_nonneg_left hscaled (by norm_num : (0:ℝ) ≤ 2)
    convert hscaled2 using 1 <;> ring
  have hcomb : 2*s*vd+2*E^2*y^2/d ≤ 2*E*y+2*E^2*A := by
    rw [hchain']
    nlinarith [hscaled']
  rw [hv]
  have hsq : (E*y)^2 = E^2*y^2 := by ring
  rw [hsq]
  have hcombD := mul_le_mul_of_nonneg_left hcomb hd.le
  field_simp [hd.ne'] at hcombD
  rw [show E*y-E^2*y^2/d+E^2*A =
      (d*(E*y)-E^2*y^2+d*E^2*A)/d by field_simp] 
  apply (le_div_iff₀ hd).2
  nlinarith [hcombD]

/-- Convert a physical derivative to the derivative with respect to
s=1-exp(-2t). The relation V(scale t)=(exp(2t)-1)y(t) is required on the
whole time axis so the chain rule identifies the actual derivative. -/
theorem scale_rate_change {d t A yd vd : ℝ} {y V : ℝ → ℝ}
    (hd : 0 < d)
    (hy : HasDerivAt y yd t) (hv : HasDerivAt V vd (scale t))
    (hlink : ∀ r, V (scale r) = (Real.exp (2*r)-1)*y r)
    (hrate : yd/2+y t+(y t)^2/d ≤ A) :
    scale t*vd ≤ V (scale t)-V (scale t)^2/d+
      (Real.exp (2*t)-1)^2*A := by
  have hscale : HasDerivAt scale (2*Real.exp (-2*t)) t := by
    unfold scale
    have he := (((hasDerivAt_id' t).const_mul (-2:ℝ)).exp)
    convert (hasDerivAt_const t (1:ℝ)).sub he using 1
    ring_nf
  have he : HasDerivAt (fun r => Real.exp (2*r)-1)
      (2*Real.exp (2*t)) t := by
    have he' := (((hasDerivAt_id' t).const_mul (2:ℝ)).exp).sub_const 1
    convert he' using 1
    ring_nf
  have hprod := he.mul hy
  have hcomp := hv.comp t hscale
  have hfun : (fun r => V (scale r)) =
      (fun r => (Real.exp (2*r)-1)*y r) := funext hlink
  have hcomp' : HasDerivAt (fun r => (Real.exp (2*r)-1)*y r)
      (vd*(2*Real.exp (-2*t))) t := by
    rw [← hfun]
    exact hcomp
  have hchain : 2*Real.exp (-2*t)*vd =
      2*Real.exp (2*t)*y t+(Real.exp (2*t)-1)*yd := by
    have heq := hprod.unique hcomp'
    simpa only [mul_comm, mul_left_comm, mul_assoc] using heq.symm
  have hscaleE : scale t = Real.exp (-2*t)*(Real.exp (2*t)-1) := by
    have hu : Real.exp (2*t)*Real.exp (-2*t) = 1 := by
      rw [← Real.exp_add]
      norm_num
    unfold scale
    nlinarith
  have hchain' : 2*Real.exp (-2*t)*vd =
      2*((Real.exp (2*t)-1)+1)*y t+(Real.exp (2*t)-1)*yd := by
    simpa [show Real.exp (2*t)-1+1=Real.exp (2*t) by ring] using hchain
  have hcore := scale_rate_algebra hscaleE (hlink t) hchain' hd hrate
  exact hcore

/-- If the physical source is A, multiplication by the square of the
exponential clock produces the s-clock source. -/
theorem source_clock_identity {d : ℕ} {t q n β R S : ℝ}
    (hd : 2 ≤ d) (hq : q = (d:ℝ)-1)
    (hn : n = (d:ℝ)/q) (hβ : β = 1/q)
    (hR : R = Real.exp (-4*n*t)) :
    (Real.exp (2*t)-1)^2*(n*R/q*S) =
      (1+β)*β*Real.exp (-4*β*t)*(scale t)^2*S := by
  have hqpos : 0 < q := by
    rw [hq]
    have hd' : 1 < (d:ℝ) := by exact_mod_cast (show 1 < d by omega)
    linarith
  have hβn : n = 1+β := by
    have hdq : (d:ℝ) = q+1 := by linarith [hq]
    rw [hn, hβ, hdq]
    field_simp [hqpos.ne']
  have hu : Real.exp (2*t)*Real.exp (-2*t) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hs : scale t = (Real.exp (2*t)-1)*Real.exp (-2*t) := by
    unfold scale
    nlinarith
  have hexp : Real.exp (4*t)*Real.exp (-4*n*t) =
      Real.exp (-4*β*t) := by
    rw [← Real.exp_add]
    congr 1
    rw [hβn]
    field_simp
    ring
  have hcoef : n/q = n*β := by
    rw [hβ]
    field_simp
  have hE : Real.exp (2*t)-1 = scale t*Real.exp (2*t) := by
    calc
      Real.exp (2*t)-1 =
          (Real.exp (2*t)-1)*(Real.exp (2*t)*Real.exp (-2*t)) := by rw [hu]; ring
      _ = scale t*Real.exp (2*t) := by rw [hs]; ring
  have hclock : (Real.exp (2*t)-1)^2 =
      (scale t)^2*Real.exp (4*t) := by
    rw [hE, mul_pow]
    have hsq : Real.exp (2*t)^2 = Real.exp (4*t) := by
      calc
        Real.exp (2*t)^2 = Real.exp (2*t)*Real.exp (2*t) := by ring
        _ = Real.exp (2*t+2*t) := by rw [← Real.exp_add]
        _ = Real.exp (4*t) := by congr 1; ring
    rw [hsq]
  calc
    (Real.exp (2*t)-1)^2*(n*R/q*S) =
        n/q*S*(scale t)^2*(Real.exp (4*t)*Real.exp (-4*n*t)) := by
          rw [hR, hclock]
          ring
    _ = n*β*Real.exp (-4*β*t)*(scale t)^2*S := by
          rw [hexp, hcoef]
          ring
    _ = (1+β)*β*Real.exp (-4*β*t)*(scale t)^2*S := by rw [hβn]

/-- Product with the excess over dimension turns the Riccati estimate into
the derivative input used by the late barrier. -/
theorem excess_product_derivative {d s K v vd : ℝ} {V : ℝ → ℝ}
    (hs : 0 < s) (hd : 0 < d)
    (hv : HasDerivAt V vd s)
    (hrate : s*vd ≤ v-v^2/d+K)
    (hv0 : V s = v) :
    let G : ℝ → ℝ := fun x => x*(V x-d)
    HasDerivAt G (v-d+s*vd) s ∧
      deriv G s ≤ K-(G s/s)^2/d := by
  dsimp
  have hG : HasDerivAt (fun x => x*(V x-d)) (v-d+s*vd) s := by
    have h := (hasDerivAt_id' s).mul (hv.sub (hasDerivAt_const s d))
    have hfun : (fun x => x*(V x-d)) =
        (fun x => x) * (V-fun _ => d) := by funext x; rfl
    rw [hfun]
    simpa [Pi.sub_apply, hv0] using h
  refine ⟨hG, ?_⟩
  have hderiv : deriv (fun x => x*(V x-d)) s = v-d+s*vd := hG.deriv
  rw [hderiv, hv0]
  have hratio : s*(v-d)/s = v-d := by field_simp
  rw [hratio]
  have hrateD : d*(s*vd) ≤ d*v-v^2+d*K := by
    have hh := mul_le_mul_of_nonneg_left hrate hd.le
    field_simp [hd.ne'] at hh
    nlinarith [hh]
  rw [show K-(v-d)^2/d = (d*K-(v-d)^2)/d by field_simp]
  apply (le_div_iff₀ hd).2
  nlinarith [hrateD]

/-- Push the physical differential inequality all the way to the derivative
form used in DirectionalInput. The clock identity is valid for q=1 as well. -/
theorem physical_rate_to_G_derivative {d : ℕ} {t q n β R S yd vd : ℝ}
    {y V : ℝ → ℝ} (hd : 2 ≤ d) (ht : 0 < t)
    (hq : q = (d:ℝ)-1) (hn : n = (d:ℝ)/q) (hβ : β = 1/q)
    (hR : R = Real.exp (-4*n*t))
    (hy : HasDerivAt y yd t) (hv : HasDerivAt V vd (scale t))
    (hlink : ∀ r, V (scale r) = (Real.exp (2*r)-1)*y r)
    (hphysical : yd/2+y t+(y t)^2/(d:ℝ) ≤ n*R/q*S) :
    let G : ℝ → ℝ := fun x => x*(V x-(d:ℝ))
    HasDerivAt G (V (scale t)-(d:ℝ)+scale t*vd) (scale t) ∧
      deriv G (scale t) ≤
        (1+β)*β*Real.exp (-4*β*t)*(scale t)^2*S-
          (G (scale t)/scale t)^2/(d:ℝ) := by
  have hdpos : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hspos : 0 < scale t := (scale_range ht).1
  have hrate := scale_rate_change hdpos hy hv hlink hphysical
  have hclock := source_clock_identity (S := S) hd hq hn hβ hR
  have hG := excess_product_derivative (v := V (scale t)) hspos hdpos hv hrate rfl
  refine ⟨hG.1, ?_⟩
  simpa only [hclock] using hG.2

#print axioms scale_rate_algebra
#print axioms scale_rate_change
#print axioms source_clock_identity
#print axioms excess_product_derivative
#print axioms physical_rate_to_G_derivative

end
end Landau.Sharp

