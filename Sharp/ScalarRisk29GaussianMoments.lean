module
public import Sharp.ScalarRisk29Core
@[expose] public section
namespace Landau.Sharp
open MeasureTheory ProbabilityTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ScalarRisk

def e2 (t : ℝ) : ℝ := Real.exp (t^2)

def e2d1 (t : ℝ) : ℝ := 2*t*Real.exp (t^2)

def e2d2 (t : ℝ) : ℝ := (2+4*t^2)*Real.exp (t^2)

def e2d3 (t : ℝ) : ℝ := (12*t+8*t^3)*Real.exp (t^2)

def e2d4 (t : ℝ) : ℝ := (12+48*t^2+16*t^4)*Real.exp (t^2)

private theorem e2_deriv : deriv e2 = e2d1 := by
  ext t
  have hs : HasDerivAt (fun x : ℝ => x^2) (2*t) t := by
    simpa using hasDerivAt_pow 2 t
  have he := (Real.hasDerivAt_exp (t^2)).comp t hs
  change deriv (Real.exp ∘ (fun x : ℝ => x^2)) t = 2*t*Real.exp (t^2)
  rw [he.deriv]
  ring

private theorem e2d1_deriv : deriv e2d1 = e2d2 := by
  ext t
  have hs : HasDerivAt (fun x : ℝ => x^2) (2*t) t := by
    simpa using hasDerivAt_pow 2 t
  have he := (Real.hasDerivAt_exp (t^2)).comp t hs
  have hl : HasDerivAt (fun x : ℝ => 2*x) 2 t := by
    simpa using (hasDerivAt_id t).const_mul 2
  change deriv ((fun x : ℝ => 2*x) * (Real.exp ∘ (fun x : ℝ => x^2))) t =
    (2+4*t^2)*Real.exp (t^2)
  rw [(hl.mul he).deriv]
  simp only [Function.comp_apply]
  ring

private theorem e2d2_deriv : deriv e2d2 = e2d3 := by
  ext t
  have hs : HasDerivAt (fun x : ℝ => x^2) (2*t) t := by
    simpa using hasDerivAt_pow 2 t
  have he := (Real.hasDerivAt_exp (t^2)).comp t hs
  have hp : HasDerivAt (fun x : ℝ => 2+4*x^2) (8*t) t := by
    convert (hs.const_mul 4).const_add 2 using 1
    ring
  change deriv ((fun x : ℝ => 2+4*x^2) * (Real.exp ∘ (fun x : ℝ => x^2))) t =
    (12*t+8*t^3)*Real.exp (t^2)
  rw [(hp.mul he).deriv]
  simp only [Function.comp_apply]
  ring

private theorem e2d3_deriv : deriv e2d3 = e2d4 := by
  ext t
  have hs : HasDerivAt (fun x : ℝ => x^2) (2*t) t := by
    simpa using hasDerivAt_pow 2 t
  have hc : HasDerivAt (fun x : ℝ => x^3) (3*t^2) t := by
    simpa using hasDerivAt_pow 3 t
  have he := (Real.hasDerivAt_exp (t^2)).comp t hs
  have hp : HasDerivAt (fun x : ℝ => 12*x+8*x^3) (12+24*t^2) t := by
    have hl : HasDerivAt (fun x : ℝ => 12*x) 12 t := by
      simpa [mul_comm] using (hasDerivAt_id' t).const_mul 12
    convert hl.add (hc.const_mul 8) using 1
    ring
  change deriv ((fun x : ℝ => 12*x+8*x^3) * (Real.exp ∘ (fun x : ℝ => x^2))) t =
    (12+48*t^2+16*t^4)*Real.exp (t^2)
  rw [(hp.mul he).deriv]
  simp only [Function.comp_apply]
  ring

theorem iteratedDeriv_e2_four : iteratedDeriv (𝕜 := ℝ) 4 e2 (0:ℝ) = 12 := by
  rw [show (4:ℕ)=3+1 by norm_num, iteratedDeriv_succ (n:=3),
    show (3:ℕ)=2+1 by norm_num, iteratedDeriv_succ (n:=2),
    show (2:ℕ)=1+1 by norm_num, iteratedDeriv_succ (n:=1),
    show (1:ℕ)=0+1 by norm_num, iteratedDeriv_succ (n:=0),
    iteratedDeriv_zero, e2_deriv, e2d1_deriv, e2d2_deriv, e2d3_deriv]
  norm_num [e2d4]

theorem gaussianReal_fourth_moment :
    ∫ x : ℝ, x^4 ∂gaussianReal (0:ℝ) (2:ℝ).toNNReal = 12 := by
  let ν : Measure ℝ := gaussianReal (0:ℝ) (2:ℝ).toNNReal
  have hm := iteratedDeriv_mgf_zero (X := fun x : ℝ => x)
    (μ := ν) (by simp [ν]) (4:ℕ)
  have hmgf : mgf (fun x : ℝ => x) ν = e2 := by
    rw [show ν = gaussianReal (0:ℝ) (2:ℝ).toNNReal by rfl,
      mgf_fun_id_gaussianReal]
    ext t
    simp [e2]
  calc
    _ = iteratedDeriv (4:ℕ) (mgf (fun x : ℝ => x) ν) (0:ℝ) := hm.symm
    _ = iteratedDeriv (4:ℕ) e2 (0:ℝ) := by rw [hmgf]
    _ = 12 := iteratedDeriv_e2_four

end ScalarRisk
end
end Landau.Sharp
