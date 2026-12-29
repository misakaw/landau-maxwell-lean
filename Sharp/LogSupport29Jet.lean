module
public import Sharp.Poly28Product
public import Sharp.Pearl29Dual
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace LogSupport
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
variable {k i : Fin d} {n m : ℕ} {c h t : ℝ} {x : Space d}
    {μ ν : Measure (Space d)} {f g p u : Space d → ℝ} {F : ℝ → Space d → ℝ}

theorem mean_jet (hm : Chime.Moments μ) (hf : Jet univ 0 F f) :
    HasDerivAt (fun t => ∫ x, F t x ∂μ) (∫ x, f x ∂μ) 0 := by
  induction hf with
  | term hc _ =>
    simp only [integral_const_mul]
    exact (hasDerivWithinAt_univ.mp hc).mul_const _
  | add ha hb ih ik =>
    have h (t : ℝ) := hm (ha.poly t).choose_spec
    have h' (t : ℝ) := hm (hb.poly t).choose_spec
    simp only [integral_add (hm ha.dot.choose_spec) (hm hb.dot.choose_spec),
      integral_add (h _) (h' _)]
    exact ih.add ik

theorem coord_jet (i k : Fin d) :
    Jet univ 0 (fun (t : ℝ) (x : Space d) => (x - t • e k) i)
      (fun _ => -(if k=i then (1:ℝ) else 0)) := by
  have hc := (hasDerivAt_id (0:ℝ)).hasDerivWithinAt (s:=Set.univ)
  have hi := Jet.frozen (S:=univ) (t:=0) (Poly.variable i)
  have hh := Jet.const (d:=d) (hc.mul_const (e k i))
  simpa only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,e,id_eq,zero_sub,one_mul] using hi.sub hh

theorem shift_jet (k : Fin d) (hf : Poly n f) :
    Jet univ 0 (fun t x => f (x-t • e k)) (fun x => -D k f x) := by
  induction hf with
  | const n c =>
    simp only [D_const,neg_zero]
    exact Jet.frozen (Poly.const n c)
  | add hf hg hi hj =>
    simp only [D_add _ _ hf.smooth hg.smooth,neg_add]
    exact hi.add hj
  | @smul a n f hf hi =>
    have he (x : Space d) : -D k (fun y => a*f y) x = a*(-D k f x) := by
      rw [D_mul k x (f:=fun _ => a) contDiff_const hf.smooth,D_const]
      ring
    simp only [he]
    exact hi.smul a
  | step _ hi => exact hi
  | @coord i n f hf hi =>
    have he (x : Space d) : -D k (fun y => y i*f y) x =
        -(if k=i then (1:ℝ) else 0)*f x+x i*(-D k f x) := by
      rw [D_mul k x (f:=fun y => y i) (by fun_prop) hf.smooth,D_coord]
      ring
    simp only [he]
    simpa only [zero_smul,sub_zero] using (coord_jet i k).mul hi

theorem derivative (hm : Chime.Moments μ) (k : Fin d) (hf : Poly n f) :
    HasDerivAt (fun t : ℝ => ∫ x, f (x-t • e k) ∂μ) (-(∫ x, D k f x ∂μ)) 0 := by
  simpa only [integral_neg] using mean_jet hm (shift_jet k hf)

#print axioms derivative

end LogSupport
end
end Landau.Sharp
