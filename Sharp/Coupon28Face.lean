module
public import Sharp.Turn28Slope
public import Sharp.Mask28Drop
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

namespace Turn

def linear (L : Fin d → Space d) (p : Space d) (c : ℝ)
    (f : Scalar d) (x : Space d) (i j : Fin d) :=
  (1/p i)*D i f x + (c*x i/2)*L i j

def strip (L : Fin d → Space d) (p : Space d) (c : ℝ)
    (f : Scalar d) (x : Space d) (i j : Fin d) :=
  off i j*p j*(linear L p c f x i j)^2 - 2*linear L p c f x i j*rot i j (D j f) x

def offset (p : Space d) (b : Fin d → Space d) (i j k : Fin d) :=
  (if k=i then p i*b j i else 0) - (if k=j then p j*b i j else 0)

def face (L : Fin d → Space d) (p : Space d) (c : ℝ)
    (f : Scalar d) (x : Space d) (i j : Fin d) :=
  ∑ k, (1/p k)*(rot i j (D k f) x + offset p (linear L p c f x) i j k)^2

variable {L : Fin d → Space d} {p : Space d}

theorem face_nonneg (hp : ∀ i, 0 < p i) (L : Fin d → Space d) (c : ℝ)
    (f : Scalar d) (x : Space d) (i j : Fin d) :
    0 ≤ face L p c f x i j :=
  Finset.sum_nonneg fun k _ => mul_nonneg (one_div_pos.mpr (hp k)).le (sq_nonneg _)

theorem decompose (hp : ∀ i, 0 < p i) (L : Fin d → Space d) (c : ℝ)
    (f : Scalar d) (x : Space d) (i j : Fin d) :
    face L p c f x i j =
      (∑ k, (1/p k)*(rot i j (D k f) x)^2) + strip L p c f x i j + strip L p c f x j i := by
  have hh (k : Fin d) :
      (1/p k)*(rot i j (D k f) x + offset p (linear L p c f x) i j k)^2 =
        (1/p k)*(rot i j (D k f) x)^2 +
          (if k=j then strip L p c f x i j else 0) +
          (if k=i then strip L p c f x j i else 0) := by
    by_cases he : i=j
    · subst j
      simp [offset,strip,off,rot]
    by_cases hk : k=i
    · subst k
      simp only [offset,ite_eq_right he,ite_true,strip,off,ite_eq_right (Ne.symm he),rot]
      have hi := (hp i).ne'
      field_simp
      ring
    by_cases hl : k=j
    · subst k
      simp only [offset,ite_eq_right hk,ite_true,strip,off,ite_eq_right he,rot]
      have hj := (hp j).ne'
      field_simp
      ring
    simp [offset,hk,hl]
  simp only [face,hh,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem face_eq (hp : ∀ i, 0 < p i) (he : p i = p j)
    (hl : L i j = 0) (hl' : L j i = 0) (c : ℝ)
    (hf : ContDiff ℝ ∞ f) (x : Space d) :
    face L p c f x i j = dirichlet p (rot i j f) x := by
  have ha : p i * linear L p c f x j i = D j f x := by
    simp only [linear,hl',mul_zero,add_zero,he,← mul_assoc,mul_one_div_cancel (hp j).ne',one_mul]
  have hb : p j * linear L p c f x i j = D i f x := by
    simp only [linear,hl,mul_zero,add_zero,he,← mul_assoc,mul_one_div_cancel (hp j).ne',one_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [D_rot i j k x hf]
  simp only [offset,ha,hb,ite_mul,one_mul,zero_mul,add_sub_assoc]

#print axioms decompose
#print axioms face_eq

end Turn

end Dual

end
end Landau.Sharp
