module
public import Sharp.PlaneODE28Deriv
public import Sharp.PlaneCert28ColdForce
public import Sharp.PlaneCert28Physical
public import Sharp.PlaneBudget28Price

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace PlaneAxis

variable {t : ℝ}

private theorem exp_square (a : ℝ) : Real.exp a^2 = Real.exp (2*a) := by
  rw [pow_two,← Real.exp_add]
  congr 1
  ring

private theorem exp_neg_two (t : ℝ) : Real.exp (-t)^2 = Real.exp (-2*t) := by
  calc
    Real.exp (-t)^2 = Real.exp (2*(-t)) := exp_square _
    _ = Real.exp (-2*t) := by congr 1; ring

theorem physical_coefficients :
    linU (chi t) = u t ∧ linR (chi t) = R t ∧
    linE (chi t) = E t ∧ linC (chi t) = C t := by
  have hu : linU (chi t) = u t := by
    unfold linU chi u
    calc
      (1-(1-Real.exp (-t)))^2 = Real.exp (-t)^2 := by ring
      _ = Real.exp (-2*t) := exp_neg_two _
  have h2 : Real.exp (-2*t)^2 = Real.exp (-4*t) := by
    calc
      Real.exp (-2*t)^2 = Real.exp (2*(-2*t)) := exp_square _
      _ = Real.exp (-4*t) := by congr 1; ring
  have h4 : Real.exp (-4*t)^2 = Real.exp (-8*t) := by
    calc
      Real.exp (-4*t)^2 = Real.exp (2*(-4*t)) := exp_square _
      _ = Real.exp (-8*t) := by congr 1; ring
  have hr : linR (chi t) = R t := by
    unfold linR chi R
    calc
      (1-(1-Real.exp (-t)))^8 = (Real.exp (-t)^2)^4 := by ring
      _ = Real.exp (-8*t) := by
        calc
          (Real.exp (-t)^2)^4 = (Real.exp (-2*t)^2)^2 := by rw [exp_neg_two]; ring
          _ = Real.exp (-4*t)^2 := by rw [h2]
          _ = Real.exp (-8*t) := h4
  have he : linE (chi t) = E t := by
    rw [linE,hr]
    rfl
  have hc : linC (chi t) = C t := by
    rw [linC,hr,hu]
    rfl
  exact ⟨hu,hr,he,hc⟩

theorem linF_physical (ht : 0 < t) :
    linF (chi t) (remainder t) =
      E t-16*t*(u t)^2+64*t^2*R t/E t := by
  have hx := chi_pos ht
  have hx1 : chi t < 1 := by
    unfold chi
    have hp := Real.exp_pos (-t)
    linarith
  obtain ⟨_,_,hC,hE⟩ := rank_one_positive_denominators hx hx1
  rw [linF_closed_form _ _ (ne_of_gt hC) (ne_of_gt hE),rem_reconstruct ht]
  obtain ⟨hu,hr,he,hc⟩ := physical_coefficients
  rw [he,hu,hr]

theorem linG_physical (ht : 0 < t) :
    linG (chi t) (remainder t) =
      1+R t-32*t*R t/E t+16*t^2*(u t)^2+32*t^2*R t+
      128*t^2*(R t)^2*(2-R t)/(E t)^2-
      64*t^2*(R t)^2/E t+32*t^2*(R t)^2/(1+R t) := by
  have hx := chi_pos ht
  have hx1 : chi t < 1 := by
    unfold chi
    have hp := Real.exp_pos (-t)
    linarith
  obtain ⟨_,_,hC,hE⟩ := rank_one_positive_denominators hx hx1
  rw [linG_closed_form _ _ (ne_of_gt hC) (ne_of_gt hE),rem_reconstruct ht]
  obtain ⟨hu,hr,he,hc⟩ := physical_coefficients
  rw [he,hu,hr]

def rankJModel (t : ℝ) := 15/2+(u t)*(-(15/2)-16*t)

def rankJModelDeriv (t : ℝ) :=
  (-2*u t)*(-(15/2)-16*t)+(u t)*(-16)

def hotModelDerivative (t : ℝ) :=
  Real.exp (-2*t)+
  32*((-2*Real.exp (-2*t))*integralPlus t+
    Real.exp (-2*t)*kernelPlus t)+
  32*((-6*Real.exp (-6*t))*integralMinus t+
    Real.exp (-6*t)*kernelMinus t)+
  (-6*Real.exp (-6*t))*rankJModel t+
    Real.exp (-6*t)*rankJModelDeriv t-
  8*(2*t*(u t)^2+t^2*(-4*(u t)^2))-
  16*(2*t*R t+t^2*(-8*R t))

theorem hotModel_hasDerivAt :
    HasDerivAt hotModel (hotModelDerivative t) t := by
  have hid : HasDerivAt (fun z : ℝ => z) 1 t := hasDerivAt_id' t
  have hu : HasDerivAt (fun z : ℝ => Real.exp (-2*z))
      (-2*Real.exp (-2*t)) t := by
    convert ((hid.const_mul (-2)).exp) using 1
    · ring
  have hv : HasDerivAt (fun z : ℝ => Real.exp (-6*z))
      (-6*Real.exp (-6*t)) t := by
    convert ((hid.const_mul (-6)).exp) using 1
    · ring
  have hr : HasDerivAt (fun z : ℝ => Real.exp (-8*z))
      (-8*Real.exp (-8*t)) t := by
    convert ((hid.const_mul (-8)).exp) using 1
    · ring
  have hjlin : HasDerivAt (fun z : ℝ => -(15/2)-16*z) (-16) t := by
    convert (hid.const_mul (-16)).const_add (-(15/2)) using 1 <;> ring
  have hj : HasDerivAt rankJModel (rankJModelDeriv t) t := by
    convert (hu.mul hjlin).const_add (15/2) using 1
    · funext z
      simp [rankJModel,u]
    · simp [rankJModelDeriv,u]
  have hb : HasDerivAt (fun z : ℝ => (1-Real.exp (-2*z))/2)
      (Real.exp (-2*t)) t := by
    convert (hu.const_sub 1).const_mul (1/2) using 1
    · funext z
      ring
    · rw [show -(-2*Real.exp (-2*t)) = 2*Real.exp (-2*t) by ring]
      ring_nf
  have hp := (hu.mul (integralPlus_hasDerivAt t)).const_mul (32:ℝ)
  have hm := (hv.mul (integralMinus_hasDerivAt t)).const_mul (32:ℝ)
  have hj' := hv.mul hj
  have hq₁ := ((hid.pow 2).mul (hu.pow 2)).const_mul (8:ℝ)
  have hq₂ := ((hid.pow 2).mul hr).const_mul (16:ℝ)
  have hsum := (((((hb.add hp).add hm).add hj').sub hq₁).sub hq₂)
  convert hsum using 1
  · funext z
    unfold hotModel rankJModel u R
    simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply]
    ring_nf
  · unfold hotModelDerivative rankJModel rankJModelDeriv u R
    norm_num
    ring

theorem physical_E_pos (ht : 0 < t) : 0 < E t := by
  have hx := chi_pos ht
  have hx1 : chi t < 1 := by
    unfold chi
    have hp := Real.exp_pos (-t)
    linarith
  obtain ⟨_,_,_,hE⟩ := rank_one_positive_denominators hx hx1
  rw [← (physical_coefficients).2.2.1]
  exact hE

theorem thermalKernel_physical (ht : 0 < t) :
    thermalKernel t = t^2*(R t)^2/(E t*(1+R t)) := by
  have hr0 : R t ≠ 0 := ne_of_gt (Real.exp_pos (-8*t))
  have hr2 : (R t)^2 = Real.exp (-16*t) := by
    unfold R
    calc
      Real.exp (-8*t)^2 = Real.exp (2*(-8*t)) := exp_square _
      _ = Real.exp (-16*t) := by congr 1; ring
  have hexp : Real.exp (16*t)*(R t)^2 = 1 := by
    rw [hr2,← Real.exp_add,show 16*t+(-16*t)=0 by ring,Real.exp_zero]
  have hden : Real.exp (16*t)-1 = E t*(1+R t)/(R t)^2 := by
    apply (eq_div_iff (pow_ne_zero 2 hr0)).2
    unfold E
    linear_combination hexp
  rw [thermalKernel_eq t ht.ne',hden]
  have hE := physical_E_pos ht
  have hp : 0 < 1+R t := by unfold R; positivity
  field_simp [hE.ne',hr0,hp.ne']

theorem exp_scale_plus :
    Real.exp (-2*t)*kernelPlus t = thermalKernel t := by
  unfold kernelPlus
  have he : Real.exp (-2*t)*Real.exp (2*t) = 1 := by
    rw [← Real.exp_add,show -2*t+2*t=0 by ring,Real.exp_zero]
  calc
    Real.exp (-2*t)*(Real.exp (2*t)*thermalKernel t) =
        (Real.exp (-2*t)*Real.exp (2*t))*thermalKernel t := by rw [mul_assoc]
    _ = thermalKernel t := by rw [he]; ring

theorem exp_scale_minus :
    Real.exp (-6*t)*kernelMinus t = R t*thermalKernel t := by
  unfold kernelMinus R
  have he : Real.exp (-6*t)*Real.exp (-2*t) = Real.exp (-8*t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    Real.exp (-6*t)*(Real.exp (-2*t)*thermalKernel t) =
        (Real.exp (-6*t)*Real.exp (-2*t))*thermalKernel t := by rw [mul_assoc]
    _ = Real.exp (-8*t)*thermalKernel t := by rw [he]

theorem exp6_eq_u_cube : Real.exp (-6*t) = (u t)^3 := by
  have he4 : Real.exp (-4*t) = Real.exp (-2*t)^2 := by
    calc
      Real.exp (-4*t) = Real.exp (2*(-2*t)) := by congr 1; ring
      _ = Real.exp (-2*t)^2 := (exp_square _).symm
  calc
    Real.exp (-6*t) = Real.exp (-2*t+(-4*t)) := by congr 1; ring
    _ = Real.exp (-2*t)*Real.exp (-4*t) := Real.exp_add _ _
    _ = Real.exp (-2*t)*Real.exp (-2*t)^2 := by rw [he4]
    _ = (u t)^3 := by unfold u; ring

theorem exp8_eq_u_four : R t = (u t)^4 := by
  unfold R
  have he4 : Real.exp (-4*t) = Real.exp (-2*t)^2 := by
    calc
      Real.exp (-4*t) = Real.exp (2*(-2*t)) := by congr 1; ring
      _ = Real.exp (-2*t)^2 := (exp_square _).symm
  calc
    Real.exp (-8*t) = Real.exp (-4*t)^2 := by
      calc
        Real.exp (-8*t) = Real.exp (2*(-4*t)) := by congr 1; ring
        _ = Real.exp (-4*t)^2 := (exp_square _).symm
    _ = (Real.exp (-2*t)^2)^2 := by rw [he4]
    _ = (u t)^4 := by unfold u; ring

theorem hotModel_ode (ht : 0 < t) :
    HasDerivAt hotModel
      (-4*hotModel t+2*coldModel t+linF (chi t) (remainder t)) t := by
  have hd := hotModel_hasDerivAt (t:=t)
  apply hd.congr_deriv
  rw [hotModelDerivative,linF_physical ht]
  rw [exp_scale_plus (t:=t),exp_scale_minus (t:=t)]
  rw [thermalKernel_physical ht]
  rw [hotModel,coldModel,rankJModel]
  rw [exp6_eq_u_cube,exp8_eq_u_four]
  have hE := physical_E_pos ht
  have hp : 0 < 1+R t := by unfold R; positivity
  have hE' : 1-(u t)^4 ≠ 0 := by
    simpa [E,exp8_eq_u_four] using hE.ne'
  have hp' : 1+(u t)^4 ≠ 0 := by positivity
  unfold E
  rw [exp8_eq_u_four]
  unfold rankJModelDeriv
  field_simp [hE',hp']
  ring_nf

def coldModelDerivative (t : ℝ) :=
  Real.exp (-2*t)+
  32*((-2*Real.exp (-2*t))*integralPlus t+
    Real.exp (-2*t)*kernelPlus t)-
  32*((-6*Real.exp (-6*t))*integralMinus t+
    Real.exp (-6*t)*kernelMinus t)-
  ((-6*Real.exp (-6*t))*rankJModel t+
    Real.exp (-6*t)*rankJModelDeriv t)-
  16*((2*t*(R t)^2+t^2*(-16*(R t)^2))*E t-
    (t^2*(R t)^2)*(8*R t))/(E t)^2

theorem coldModel_hasDerivAt (ht : 0 < t) :
    HasDerivAt coldModel (coldModelDerivative t) t := by
  have hid : HasDerivAt (fun z : ℝ => z) 1 t := hasDerivAt_id' t
  have hu : HasDerivAt (fun z : ℝ => Real.exp (-2*z))
      (-2*Real.exp (-2*t)) t := by
    convert ((hid.const_mul (-2)).exp) using 1
    ring
  have hv : HasDerivAt (fun z : ℝ => Real.exp (-6*z))
      (-6*Real.exp (-6*t)) t := by
    convert ((hid.const_mul (-6)).exp) using 1
    ring
  have hr : HasDerivAt (fun z : ℝ => Real.exp (-8*z))
      (-8*Real.exp (-8*t)) t := by
    convert ((hid.const_mul (-8)).exp) using 1
    ring
  have hjlin : HasDerivAt (fun z : ℝ => -(15/2)-16*z) (-16) t := by
    convert (hid.const_mul (-16)).const_add (-(15/2)) using 1 <;> ring
  have hj : HasDerivAt rankJModel (rankJModelDeriv t) t := by
    convert (hu.mul hjlin).const_add (15/2) using 1
    · funext z
      simp [rankJModel,u]
    · simp [rankJModelDeriv,u]
  have hb : HasDerivAt (fun z : ℝ => (1-Real.exp (-2*z))/2)
      (Real.exp (-2*t)) t := by
    convert (hu.const_sub 1).const_mul (1/2) using 1
    · funext z
      ring
    · rw [show -(-2*Real.exp (-2*t)) = 2*Real.exp (-2*t) by ring]
      ring_nf
  have he : HasDerivAt (fun z : ℝ => 1-Real.exp (-8*z))
      (8*Real.exp (-8*t)) t := by
    convert hr.const_sub 1 using 1
    ring_nf
  have hq := ((hid.pow 2).mul (hr.pow 2)).div he (physical_E_pos ht).ne'
  have hq' : HasDerivAt
      (fun z : ℝ => z^2*(Real.exp (-8*z))^2/(1-Real.exp (-8*z)))
      (((2*t*(R t)^2+t^2*(-16*(R t)^2))*E t-
        (t^2*(R t)^2)*(8*R t))/(E t)^2) t := by
    convert hq using 1
    unfold E R
    norm_num
    ring_nf
  have hp := (hu.mul (integralPlus_hasDerivAt t)).const_mul (32:ℝ)
  have hm := (hv.mul (integralMinus_hasDerivAt t)).const_mul (32:ℝ)
  have hj' := hv.mul hj
  have hq₂ := hq'.const_mul (16:ℝ)
  have hsum := (((((hb.add hp).sub hm).sub hj').sub hq₂))
  convert hsum using 1
  · funext z
    unfold coldModel rankJModel u E R
    simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
    ring_nf
  · unfold coldModelDerivative rankJModel rankJModelDeriv u R E
    norm_num
    field_simp [(physical_E_pos ht).ne']

theorem coldModel_ode (ht : 0 < t) :
    HasDerivAt coldModel
      (-4*coldModel t+2*hotModel t+linG (chi t) (remainder t)) t := by
  have hd := coldModel_hasDerivAt ht
  apply hd.congr_deriv
  rw [coldModelDerivative,linG_physical ht]
  rw [exp_scale_plus (t:=t),exp_scale_minus (t:=t)]
  rw [thermalKernel_physical ht]
  rw [coldModel,hotModel,rankJModel]
  rw [exp6_eq_u_cube,exp8_eq_u_four]
  have hE := physical_E_pos ht
  have hp : 0 < 1+R t := by unfold R; positivity
  have hE' : 1-(u t)^4 ≠ 0 := by
    simpa [E,exp8_eq_u_four] using hE.ne'
  have hp' : 1+(u t)^4 ≠ 0 := by positivity
  unfold E
  rw [exp8_eq_u_four]
  unfold rankJModelDeriv
  field_simp [hE',hp']
  ring_nf

#print axioms physical_coefficients
#print axioms linF_physical
#print axioms linG_physical

end PlaneAxis

end
end Landau.Sharp
