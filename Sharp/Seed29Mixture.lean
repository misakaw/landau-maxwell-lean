module
public import Sharp.Seed29Rep
public import Sharp.Seed29Gaussian
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Seed
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open March (Readout)
open Flex (Mat)
open scoped Matrix
variable {n m : ℕ} {f g : Space d → ℝ} {U : Readout d}
    {A B Q : Mat d} {Y a : Space d} {i j k : Fin d}
variable {ι : Type*} [Fintype ι]

def combine (w : ι → ℝ) (F : ι → Readout d) : Readout d where
  eval f := ∑ i, w i*(F i).eval f
  add := by
    intro n f g hf hg
    simp only [fun i => (F i).add hf hg,mul_add,Finset.sum_add_distrib]
  mul := by
    intro n f hf c
    simp only [fun i => (F i).mul hf c,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem uniqueness {V : Readout d} (hu : Wick U Y Q) (hv : Wick V Y Q) (hf : Poly n f) :
    U.eval f = V.eval f := by
  obtain ⟨F,hF⟩ := exists_rep hf
  exact (hF.value hu).symm.trans (hF.value hv)

variable {P : Glide.Packet d}

theorem mixture_law {F : Fin P.size → Readout d} (hp : Sway.Proper P.w P.Q)
    (hw : ∀ i, Wick (F i) (P.Y i) (P.Q i)) (hf : Poly n f) :
    (combine P.w F).eval f = (∫ x, f x ∂P.prob) := by
  rw [Glide.Packet.prob,Sway.observed,(hp.dens P.Y).integral_formula]
  have he (x : Space d) :
      Sway.law P.w P.Q P.Y x * f x =
        ∑ i, P.w i*(Flex.normal (P.Q i) (P.Y i) x*f x) := by
    simp only [Sway.law,AngleMix.density,Sway.kernel,Finset.sum_mul,mul_assoc]
  simp only [he]
  rw [integral_finsetSum _ (fun i _ => (integrable_normal (hp.spd i) (P.Y i) hf).const_mul (P.w i))]
  change (∑ i, P.w i*(F i).eval f) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul]
  exact congrArg (P.w i*·) (uniqueness (hw i) (gaussian_wick (hp.spd i) (P.Y i)) hf)

theorem mixture_signed {F : Fin P.size → Readout d} (hp : Sway.Proper P.w P.Q)
    (hw : ∀ i, Wick (F i) (P.Y i) (P.Q i)) (hf : Poly n f) :
    (combine (fun i => P.w i*P.H i) F).eval f = P.signed f := by
  rw [Glide.Packet.signed,hp.joint_eq]
  have he (x : Space d) :
      AngleMix.numerator P.w (Sway.kernel P.Q P.Y) (fun i v => P.H i*f v) x =
        ∑ i, (P.w i*P.H i)*(Flex.normal (P.Q i) (P.Y i) x*f x) := by
    unfold AngleMix.numerator Sway.kernel
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [he]
  rw [integral_finsetSum _ (fun i _ =>
    (integrable_normal (hp.spd i) (P.Y i) hf).const_mul (P.w i*P.H i))]
  change (∑ i, P.w i*P.H i*(F i).eval f) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul]
  exact congrArg (P.w i*P.H i*·) (uniqueness (hw i) (gaussian_wick (hp.spd i) (P.Y i)) hf)

#print axioms mixture_law
#print axioms mixture_signed

end Seed
end
end Landau.Sharp
