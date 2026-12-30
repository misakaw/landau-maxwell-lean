module
public import Sharp.Basin29Functions
public import Sharp.Facet29Nominal
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Filter Topology Set
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Basin

def normX (j t : ℝ) := 1-u j t
def normN (j t : ℝ) := (normX j t-dRaw j t)/(1+j)
def normE (j t : ℝ) := normX j t-t*Facet.pZ j t
def normF (j t : ℝ) := normN j t-t^2*Facet.pC j t

private theorem u_pos_at {j t : ℝ} (hj0 : 0 ≤ j) (hj1 : j ≤ 1/3)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 103/1000) : 0 < u j t := by
  unfold u
  exact Real.rpow_pos_of_pos (base_pos hj0 hj1 ht0 ht1) _

private theorem normX_hasDerivAt {j t : ℝ} (hj0 : 0 ≤ j) (hj1 : j ≤ 1/3)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 103/1000) :
    HasDerivAt (normX j) ((base j t)^(j/(1-j))) t := by
  change HasDerivAt (fun s => 1-u j s) ((base j t)^(j/(1-j))) t
  convert (hasDerivAt_const t (1:ℝ)).sub (u_hasDerivAt hj0 hj1 ht0 ht1) using 1
  ring

theorem pZ_hasDerivAt (j t : ℝ) :
    HasDerivAt (Facet.pZ j) (Facet.pZd j t) t := by
  have h := (hasDerivAt_const t (1:ℝ)).add
    ((hasDerivAt_id t).const_mul (-j/2))
  have h := h.add (((hasDerivAt_id t).pow 2).const_mul (-j*(1-2*j)/6))
  convert h using 1
  · ext s
    dsimp [Facet.pZ]
    ring
  · dsimp [Facet.pZd]
    ring

theorem pC_hasDerivAt (j t : ℝ) :
    HasDerivAt (Facet.pC j) (Facet.pCd j t) t := by
  have h := (hasDerivAt_const t (1:ℝ)).add
    ((hasDerivAt_id t).const_mul (-5*j/3))
  have h := h.add (((hasDerivAt_id t).pow 2).const_mul ((9*j-2)*j/4))
  convert h using 1
  · ext s
    dsimp [Facet.pC]
    ring
  · dsimp [Facet.pCd]
    ring

private theorem dRaw_hasDerivAt {j t : ℝ} (hj0 : 0 ≤ j) (hj1 : j ≤ 1/3)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 103/1000) :
    HasDerivAt (dRaw j)
      ((deriv (u j) t*(1-(u j t)^(1+2*j))-
        (1+2*j)*(u j t)*(u j t)^(2*j)*deriv (u j) t)/(1+2*j)) t := by
  have hu := u_hasDerivAt hj0 hj1 ht0 ht1
  have huPos := u_pos_at hj0 hj1 ht0 ht1
  have hp0 := (Real.hasDerivAt_rpow_const (x:=u j t) (p:=1+2*j)
    (Or.inl huPos.ne')).comp t hu
  have hexp : (1+2*j)-1 = 2*j := by ring
  rw [hexp] at hp0
  have hraw := (hu.mul ((hasDerivAt_const t (1:ℝ)).sub hp0)).div_const (1+2*j)
  have hraw' : HasDerivAt (dRaw j)
      ((deriv (u j) t*(1-(u j t)^(1+2*j))-
        (1+2*j)*(u j t)*(u j t)^(2*j)*deriv (u j) t)/(1+2*j)) t := by
    convert hraw using 1
    · ext s
      rfl
    rw [hu.deriv]
    simp only [Function.comp_apply, Pi.sub_apply]
    ring
  exact hraw'

theorem normX_ode {j t : ℝ} (hj0 : 0 ≤ j) (hj1 : j ≤ 1/3)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 103/1000) :
    base j t*deriv (normX j) t = u j t := by
  have hb := base_pos hj0 hj1 ht0 ht1
  have hden : 1-j ≠ 0 := by linarith
  have hexp : j/(1-j)+1 = 1/(1-j) := by field_simp [hden]; ring
  have hpow : (base j t)^(j/(1-j))*base j t = (base j t)^(1/(1-j)) := by
    have h := Real.rpow_add hb (j/(1-j)) 1
    rw [hexp] at h
    simpa only [Real.rpow_one] using h.symm
  calc
    base j t*deriv (normX j) t = base j t*(base j t)^(j/(1-j)) := by
      rw [(normX_hasDerivAt hj0 hj1 ht0 ht1).deriv]
    _ = (base j t)^(j/(1-j))*base j t := by ring
    _ = u j t := by rw [hpow]; rfl

theorem normX_normN_differentiableAt {j t : ℝ} (hj0 : 0 ≤ j) (hj1 : j ≤ 1/3)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 103/1000) :
    DifferentiableAt ℝ (normX j) t ∧ DifferentiableAt ℝ (normN j) t := by
  have hu : DifferentiableAt ℝ (u j) t :=
    (u_hasDerivAt hj0 hj1 ht0 ht1).differentiableAt
  have hd : DifferentiableAt ℝ (dRaw j) t := by
    have hpow : DifferentiableAt ℝ (fun s => (u j s)^(1+2*j)) t := by
      have hp := (Real.hasDerivAt_rpow_const (x:=u j t) (p:=1+2*j)
        (Or.inl (u_pos_at hj0 hj1 ht0 ht1).ne')).comp t hu.hasDerivAt
      exact hp.differentiableAt
    change DifferentiableAt ℝ
      (fun s => u j s*(1-(u j s)^(1+2*j))/(1+2*j)) t
    exact (hu.mul ((hasDerivAt_const t (1:ℝ)).differentiableAt.sub hpow)).div_const (1+2*j)
  constructor
  · change DifferentiableAt ℝ (fun s => 1-u j s) t
    exact (hasDerivAt_const t (1:ℝ)).differentiableAt.sub hu
  · change DifferentiableAt ℝ (fun s => (1-u j s-dRaw j s)/(1+j)) t
    exact (((hasDerivAt_const t (1:ℝ)).differentiableAt.sub hu).sub hd).div_const (1+j)

theorem normE_normF_differentiableAt {j t : ℝ} (hj0 : 0 ≤ j) (hj1 : j ≤ 1/3)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 103/1000) :
    DifferentiableAt ℝ (normE j) t ∧ DifferentiableAt ℝ (normF j) t := by
  obtain ⟨hx, hn⟩ := normX_normN_differentiableAt hj0 hj1 ht0 ht1
  constructor
  · change DifferentiableAt ℝ (fun s => normX j s-s*Facet.pZ j s) t
    exact hx.sub (((hasDerivAt_id t).differentiableAt).mul (pZ_hasDerivAt j t).differentiableAt)
  · change DifferentiableAt ℝ (fun s => normN j s-s^2*Facet.pC j s) t
    exact hn.sub ((((hasDerivAt_id t).differentiableAt).pow 2).mul (pC_hasDerivAt j t).differentiableAt)

theorem normN_ode {j t : ℝ} (hj0 : 0 ≤ j) (hj1 : j ≤ 1/3)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 103/1000) :
    base j t*deriv (normN j) t = 2*(normX j t-(1+j)*normN j t) := by
  have hxD := normX_hasDerivAt hj0 hj1 ht0 ht1
  have hd := dRaw_hasDerivAt hj0 hj1 ht0 ht1
  have hnD : HasDerivAt (normN j)
      (((base j t)^(j/(1-j))-
        (deriv (u j) t*(1-(u j t)^(1+2*j))-
          (1+2*j)*(u j t)*(u j t)^(2*j)*deriv (u j) t)/(1+2*j))/(1+j)) t := by
    have hh := (hxD.sub hd).div_const (1+j)
    exact hh
  have hden : 1+j ≠ 0 := by linarith
  have hmul : (1+j)*(base j t*deriv (normN j) t) =
      base j t*deriv (normX j) t-base j t*deriv (dRaw j) t := by
    rw [hnD.deriv, hxD.deriv, hd.deriv]
    field_simp [hden]
  have hx := normX_ode hj0 hj1 ht0 ht1
  have hu := u_hasDerivAt hj0 hj1 ht0 ht1
  have hb := base_pos hj0 hj1 ht0 ht1
  have hdenj : 1-j ≠ 0 := by linarith
  have hexp : j/(1-j)+1=1/(1-j) := by field_simp [hdenj]; ring
  have hpow : (base j t)^(j/(1-j))*base j t = u j t := by
    have h := Real.rpow_add hb (j/(1-j)) 1
    rw [hexp] at h
    simpa only [Real.rpow_one, u] using h.symm
  have hdval : base j t*deriv (dRaw j) t =
      -u j t*(1-(2+2*j)*(u j t)^(1+2*j))/(1+2*j) := by
    rw [hd.deriv]
    have hupow : (u j t)*(u j t)^(2*j) = (u j t)^(1+2*j) := by
      calc
        (u j t)*(u j t)^(2*j) = (u j t)^1*(u j t)^(2*j) := by simp
        _ = (u j t)^(1+2*j) := (Real.rpow_add (u_pos_at hj0 hj1 ht0 ht1) 1 (2*j)).symm
    rw [hu.deriv]
    simp only [mul_neg, sub_neg_eq_add]
    calc
      base j t * ((-base j t^(j/(1-j))*(1-(u j t)^(1+2*j))+
        (1+2*j)*(u j t)*(u j t)^(2*j)*base j t^(j/(1-j)))/(1+2*j)) =
          (-((base j t)^(j/(1-j))*base j t)*(1-(u j t)^(1+2*j))+
            (1+2*j)*(u j t)*((base j t)^(j/(1-j))*base j t)*(u j t)^(2*j))/(1+2*j) := by ring
      _ = (-u j t*(1-(u j t)^(1+2*j))+
            (1+2*j)*(u j t)*u j t*(u j t)^(2*j))/(1+2*j) := by rw [hpow]
      _ = -u j t*(1-(2+2*j)*(u j t)^(1+2*j))/(1+2*j) := by
        rw [← hupow]
        ring
  have hD : normX j t-(1+j)*normN j t=dRaw j t := by
    unfold normN
    field_simp [hden]
    ring
  apply (mul_left_cancel₀ hden)
  rw [hmul, hx, hdval, hD]
  unfold dRaw
  have hdenq : 1+2*j ≠ 0 := by linarith
  field_simp [hdenq]
  ring_nf
  rfl

theorem normE_zero (j : ℝ) : normE j 0 = 0 := by
  simp [normE, normX, u, base, Facet.pZ]

theorem normF_zero (j : ℝ) : normF j 0 = 0 := by
  simp [normF, normN, normX, u, base, dRaw, Facet.pC]

theorem normE_eq_z {j t : ℝ} (ht : 0 < t) :
    normE j t = t*(z j t-Facet.pZ j t) := by
  have hz : normX j t=t*z j t := by
    unfold normX z zRaw
    simp [ne_of_gt ht]
    field_simp
  unfold normE
  rw [hz]
  ring

theorem normF_eq_c0 {j t : ℝ} (hj : 0 ≤ j) (ht : 0 < t) :
    normF j t = t^2*(c0 j t-Facet.pC j t) := by
  have hden : 1+j ≠ 0 := by linarith
  have hn : normN j t=t^2*c0 j t := by
    unfold normN c0 cRaw normX
    simp [ne_of_gt ht]
    field_simp [hden, ht.ne']
  unfold normF
  rw [hn]
  ring

end Basin
end
end Landau.Sharp
