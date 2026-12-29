module
public import Sharp.Turn28Path
public import Sharp.Poly28Squares
public import Sharp.Poly28Law
public import Sharp.SplitHeat29OrbitCurrent
public import Landau.Prepared
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

def spinEnergy {d : ℕ} (ν : Curve d) (F : ℝ → Scalar d) (s : ℝ) :=
  ∫ x, (F s x)^2 ∂ν s

def spinRotation {d : ℕ} (ν : Curve d) (F : ℝ → Scalar d)
    (i j : Fin d) (s : ℝ) := ∫ x, rot i j (F s) x ∂ν s

def spinDirichlet {d : ℕ} (A : Scheme d) (ν : Curve d) (F : ℝ → Scalar d)
    (s : ℝ) := ∫ x, Turn.dirichlet (A.p s) (F s) x ∂ν s

def spinDissipation {d : ℕ} (A : Scheme d) (ν : Curve d) (F : ℝ → Scalar d)
    (s : ℝ) := ∫ x, form (A.M s) (F s) x ∂ν s

def spinAxisEnergy {d : ℕ} (ν : Curve d) (F : ℝ → Scalar d)
    (j : Fin d) (s : ℝ) := ∫ x, (D j (F s) x)^2 ∂ν s

def spinMixed {d : ℕ} (ν : Curve d) (F : ℝ → Scalar d)
    (i j : Fin d) (s : ℝ) := -∫ x, D i (D j (F s)) x ∂ν s

theorem spin_energy_deriv {d : ℕ} {A : Scheme d} {ν : Curve d} {a b : ℝ}
    {n : ℕ} {F : ℝ → Scalar d} (hn : 2 ≤ n)
    (hl : Law A.M ν) (ha : 0 ≤ a)
    (hRun : Running A.M a b (source hn (fun _ => 0)) F)
    {s : ℝ} (hs : s ∈ Ioo a b) :
    HasDerivAt (spinEnergy ν F) (2*spinDissipation A ν F s) s := by
  have hjet := hRun.2 s (Ioo_subset_Icc_self hs)
  have hmean := hjet.sq.mean_diff hl (fun _ hx => ha.trans hx.1)
    (Ioo_subset_Icc_self hs) (ha.trans_lt hs.1)
  have hat := hmean.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  convert hat using 1
  · rfl
  · have hpolyF := hRun.1 s
    have hpolyDot : Poly n (-Velocity.backward (A.M s) (F s)) := by
      convert (hpolyF.backward (A.M s)).smul (-1) using 1
      ext x
      change -Velocity.backward (A.M s) (F s) x = -1 * Velocity.backward (A.M s) (F s) x
      ring
    have hI1raw : Integrable
        (fun x => F s x * (-Velocity.backward (A.M s) (F s) x)) (ν s) :=
      hl.integrable (hpolyF.mul hpolyDot) s (ha.trans_lt hs.1).le
    have hI1 : Integrable
        (fun x => 2*F s x * (-Velocity.backward (A.M s) (F s) x + (source hn (fun _ => 0) s).val x)) (ν s) := by
      convert hI1raw.const_mul 2 using 1
      ext x
      simp [source, Turn.zero_quad]
      ring
    have hI2 : Integrable (Velocity.backward (A.M s) (fun x => (F s x)^2)) (ν s) :=
      hl.integrable ((hpolyF.pow 2).backward _) s (ha.trans_lt hs.1).le
    calc
      2 * (∫ x, form (A.M s) (F s) x ∂ν s) =
          ∫ x, 2*form (A.M s) (F s) x ∂ν s := by rw [integral_const_mul]
      _ = ∫ x, (2*F s x*(fun x => -Velocity.backward (A.M s) (F s) x +
          (source hn (fun _ => 0) s).val x) x +
          Velocity.backward (A.M s) (fun v => (F s v)^2) x) ∂ν s := by
        apply integral_congr_ae
        filter_upwards with x
        simp [source, Turn.zero_quad]
        have hp := product_square (A.M s) (hjet.smooth s) x
        rw [hp]
        ring
      _ = _ := integral_add hI1 hI2

theorem spin_rotation_deriv {d : ℕ} {A : Scheme d} {ν : Curve d} {a b : ℝ}
    {n : ℕ} {F : ℝ → Scalar d} {i j : Fin d} (hn : 2 ≤ n)
    (hl : Law A.M ν)
    (ha : 0 ≤ a)
    (hRun : Running A.M a b (source hn (fun _ => 0)) F)
    {s : ℝ} (hs : s ∈ Ioo a b) :
    HasDerivAt (spinRotation ν F i j)
      (2*(A.M s i-A.M s j)*∫ x, D i (D j (F s)) x ∂ν s) s := by
  have hjet := hRun.2 s (Ioo_subset_Icc_self hs)
  have hchange := Turn.rot_change hjet i j
  have hmean := hchange.integrate hl (fun _ hx => ha.trans hx.1)
    (Ioo_subset_Icc_self hs) (ha.trans_lt hs.1)
  have hat := hmean.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  change HasDerivAt (fun s => ∫ x, rot i j (F s) x ∂ν s)
    (2*(A.M s i-A.M s j)*∫ x, D i (D j (F s)) x ∂ν s) s
  convert hat using 1
  rw [integral_const_mul]

theorem form_poly {d : ℕ} {M : Space d} {f : Scalar d}
    {n : ℕ} (hf : Poly n f) : Poly (n*2) (form M f) := by
  have hb : Poly (n*2) (fun x => ∑ i, M i*(D i f x)^2) :=
    Poly.sum (F:=fun i x => M i*(D i f x)^2) Finset.univ fun i _ =>
      ((hf.dx i).pow 2).smul _
  have ha : Poly (n*2) (fun x => (1/order d/2)*∑ i, ∑ j, (rot i j f x)^2) := by
    let P : Fin d × Fin d → Scalar d := fun p => fun x => (1/order d/2)*(rot p.1 p.2 f x)^2
    have hpair : Poly (n*2) (fun x => ∑ p : Fin d × Fin d, P p x) :=
      Poly.sum (F:=P) Finset.univ fun p _ => ((hf.spin p.1 p.2).pow 2).smul _
    have hs : (fun x => (1/order d/2)*∑ i, ∑ j, (rot i j f x)^2) =
        (fun x => ∑ p : Fin d × Fin d, P p x) := by
      funext x
      simp [P, ← Finset.mul_sum, Fintype.sum_prod_type]
    rw [hs]
    exact hpair
  convert hb.add ha using 1
  · funext x
    simp [form,Landau.Angular.half]
    ring

theorem spin_energy_bounds {d : ℕ} {A : Scheme d} {ν : Curve d}
    {s : ℝ} {n : ℕ} {f : Scalar d} (hl : Law A.M ν) (hs : 0 ≤ s)
    (hd : 2 ≤ d)
    (hf : Poly n f) (hM : ∀ k, 0 ≤ A.M s k)
    (hinv : ∀ k, 1/(A.p s k) ≤ A.M s k) (j : Fin d) :
    (∫ x, Turn.dirichlet (A.p s) f x ∂ν s) ≤
        ∫ x, form (A.M s) f x ∂ν s ∧
      A.M s j*(∫ x, (D j f x)^2 ∂ν s) ≤
        ∫ x, form (A.M s) f x ∂ν s := by
  have hdir : Poly (n*2) (Turn.dirichlet (A.p s) f) :=
    SplitHeat.Orbit.dirichlet_poly (A.p s) hf
  have hform := form_poly (M:=A.M s) hf
  have haxis : Poly (n*2) (fun x => (D j f x)^2) := (hf.dx j).pow 2
  have hId := hl.integrable hdir s hs
  have hIf := hl.integrable hform s hs
  have hIa := hl.integrable haxis s hs
  constructor
  · apply integral_mono hId hIf
    intro x
    have hsum := Finset.sum_le_sum (s:=Finset.univ) fun k _ =>
      mul_le_mul_of_nonneg_right (hinv k) (sq_nonneg (D k f x))
    have hAng : 0 ≤ (1/order d)*Landau.Angular.half
        (fun i k => (rot i k f x)^2) := by
      apply mul_nonneg
      · exact div_nonneg zero_le_one (order_pos hd).le
      · exact Landau.Velocity.half_nonnegative fun i k => sq_nonneg _
    unfold Turn.dirichlet form
    linarith
  · rw [← integral_const_mul]
    apply integral_mono (hIa.const_mul _) hIf
    intro x
    have hj : A.M s j*(D j f x)^2 ≤ ∑ k, A.M s k*(D k f x)^2 :=
      Finset.single_le_sum (f:=fun k => A.M s k*(D k f x)^2)
        (fun k _ => mul_nonneg (hM k) (sq_nonneg _)) (Finset.mem_univ j)
    have hAng : 0 ≤ (1/order d)*Landau.Angular.half
        (fun i k => (rot i k f x)^2) := by
      apply mul_nonneg
      · exact div_nonneg zero_le_one (order_pos hd).le
      · exact Landau.Velocity.half_nonnegative fun i k => sq_nonneg _
    unfold form
    linarith

end Dual
end
end Landau.Sharp
