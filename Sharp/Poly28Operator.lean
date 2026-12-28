module
public import Sharp.Poly28Base
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

theorem Poly.deriv_coord (i : Fin d) (h : Poly n f) :
    Poly (n-1) (D i f) ∧ (∀ j : Fin d, Poly n (fun v => v j * D i f v)) := by
  induction h with
  | const n a =>
    have e : D i (fun _ : Space d => a) = fun _ => 0 := funext fun v => D_const i v a
    rw [e]
    exact ⟨.const _ _,fun _ => by simpa using Poly.const (d:=d) n 0⟩
  | @add n f g hf hg ha hb =>
    have e : D i (fun v => f v + g v) = fun v => D i f v + D i g v :=
      funext fun v => D_add i v hf.smooth hg.smooth
    rw [e]
    exact ⟨ha.1.add hb.1,fun j => by simpa only [mul_add] using (ha.2 j).add (hb.2 j)⟩
  | @smul a n f hf ha =>
    have e : D i (fun v => a * f v) = fun v => a * D i f v := by
      funext v
      rw [D_mul i v (f:=fun _ => a) contDiff_const hf.smooth,D_const,zero_mul,zero_add]
    rw [e]
    refine ⟨ha.1.smul a,fun j => ?_⟩
    simpa only [mul_left_comm _ a] using (ha.2 j).smul a
  | step _ ha => exact ⟨ha.1.mono (by omega),fun j => (ha.2 j).step⟩
  | @coord k n f hf ha =>
    have e : D i (fun v => v k * f v) =
        fun v => (if i=k then (1:ℝ) else 0) * f v + v k * D i f v :=
      funext fun v => by rw [D_mul i v (f:=fun v => v k) (by fun_prop) hf.smooth,D_coord]
    rw [e]
    have h' := (hf.smul (if i=k then 1 else 0)).add (ha.2 k)
    exact ⟨h',fun j => h'.coord j⟩

theorem Poly.partial (i : Fin d) (h : Poly n f) : Poly (n-1) (D i f) :=
  (h.deriv_coord i).1

theorem Poly.dx (i : Fin d) (h : Poly n f) : Poly n (D i f) :=
  (h.partial i).mono (by omega)

theorem Poly.spin (i j : Fin d) (h : Poly n f) : Poly n (rot i j f) :=
  ((h.deriv_coord j).2 i).sub ((h.deriv_coord i).2 j)

theorem Poly.euler (h : Poly n f) : Poly n (Velocity.euler f) :=
  Poly.sum (F:=fun i v => v i * D i f v) Finset.univ fun i _ => (h.deriv_coord i).2 i

theorem Poly.backward (M : Space d) (h : Poly n f) :
    Poly n (Velocity.backward M f) := by
  have ht := Poly.sum (F:=fun i v => M i * D i (D i f) v) Finset.univ
    fun i _ => ((h.dx i).dx i).smul (M i)
  have hr := Poly.sum (F:=fun i v => ∑ j, rot i j (rot i j f) v) Finset.univ
    fun i _ => Poly.sum (F:=fun j v => rot i j (rot i j f) v) Finset.univ
      fun j _ => (h.spin i j).spin i j
  have he : Velocity.backward M f = fun v =>
      (∑ i, M i * D i (D i f) v) + (1/order d) *
        (1/2 * ∑ i, ∑ j, rot i j (rot i j f) v) - Velocity.euler f v := by
    funext v
    rw [Velocity.backward,laplace_weights]
    unfold half
    ring
  rw [he]
  exact (ht.add ((hr.smul (1/2)).smul (1/order d))).sub h.euler

#print axioms Poly.partial
#print axioms Poly.backward

end Dual

end
end Landau.Sharp
