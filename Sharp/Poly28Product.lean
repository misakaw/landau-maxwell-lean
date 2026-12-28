module
public import Sharp.Poly28Jet
public import Sharp.Poly28Maps
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

variable {S : Set ℝ} {F G : ℝ → Space d → ℝ}

theorem Jet.left (h : Jet S t F f) (hg : Poly n g) :
    Jet S t (fun s v => g v * F s v) (fun v => g v * f v) := by
  induction h with
  | @term c a k f hc hf =>
    convert Jet.term hc (hg.mul hf) using 1
    · funext s v
      ring
    funext v
    ring
  | add _ _ ha hb => simpa only [mul_add] using ha.add hb

theorem Jet.mul (h : Jet S t F f) (k : Jet S t G g) :
    Jet S t (fun s v => F s v * G s v) (fun v => f v * G t v + F t v * g v) := by
  induction h with
  | @term c a n f hc hf =>
    simpa only [mul_assoc] using (k.left hf).scale hc
  | add _ _ ha hb =>
    simp only [add_mul]
    convert ha.add hb using 1
    funext v
    ring

theorem Jet.sq (h : Jet S t F f) :
    Jet S t (fun s v => F s v ^ 2) (fun v => 2 * F t v * f v) := by
  simp only [pow_two]
  convert h.mul h using 1
  funext v
  ring

theorem Jet.dx (i : Fin d) (h : Jet S t F f) :
    Jet S t (fun s => D i (F s)) (D i f) := by
  induction h with
  | @term c a n f hc hf =>
    have he (b : ℝ) : D i (fun v => b * f v) = fun v => b * D i f v := by
      funext v
      rw [D_mul i v (f:=fun _ => b) contDiff_const hf.smooth,D_const]
      ring
    simp only [he]
    exact Jet.term hc (hf.dx i)
  | @add F G f g ha hb h k =>
    have fd := (ha.dot).choose_spec.smooth
    have gd := (hb.dot).choose_spec.smooth
    convert h.add k using 1
    · funext s v
      exact D_add i v (ha.smooth s) (hb.smooth s)
    funext v
    exact D_add i v fd gd

theorem Jet.spin (i j : Fin d) (h : Jet S t F f) :
    Jet S t (fun s => rot i j (F s)) (rot i j f) :=
  ((h.dx j).left (Poly.variable i)).sub ((h.dx i).left (Poly.variable j))

theorem Jet.frozen_op (M : Space d) (h : Jet S t F f) :
    Jet S t (fun s => Velocity.backward M (F s)) (Velocity.backward M f) := by
  induction h with
  | @term c a n f hc hf =>
    have he (b : ℝ) : Velocity.backward M (fun v => b * f v) =
        fun v => b * Velocity.backward M f v := by
      let p : Trial d n := ⟨f,hf⟩
      have hk := congrArg Subtype.val (map_smul (op n M) b p)
      rw [op_val] at hk
      change Velocity.backward M (fun v => b * f v) = b • (op n M p).val at hk
      rw [op_val] at hk
      exact hk
    simp only [he]
    exact Jet.term hc (hf.backward M)
  | @add F G f g ha hb h k =>
    have add {u v : Space d → ℝ} (hu : ∃ n, Poly n u) (hv : ∃ m, Poly m v) :
        Velocity.backward M (fun x => u x + v x) =
          fun x => Velocity.backward M u x + Velocity.backward M v x := by
      obtain ⟨n,hn⟩ := hu
      obtain ⟨m,hm⟩ := hv
      let p : Trial d (max n m) := ⟨u,hn.mono (le_max_left _ _)⟩
      let q : Trial d (max n m) := ⟨v,hm.mono (le_max_right _ _)⟩
      have hk := congrArg Subtype.val (map_add (op _ M) p q)
      rw [op_val,Submodule.coe_add,Submodule.coe_add,op_val,op_val] at hk
      exact hk
    convert h.add k using 1
    · funext s
      exact add (ha.poly s) (hb.poly s)
    exact add ha.dot hb.dot

#print axioms Jet.mul
#print axioms Jet.dx
#print axioms Jet.frozen_op

end Dual

end
end Landau.Sharp
