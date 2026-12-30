module
public import Sharp.Market29Invoice
public import Sharp.Market29Group
@[expose] public section
namespace Landau.Sharp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Market

open Quarry (Index Param Part bill meanParts covParts)
open Crate (Poly Quota Record config)
open Splice (ID)
variable {x y a b : ℝ} {z p : Param}

variable {m : Plan} {j : ℝ} {n : ℕ} {u : Part} {s : List Part} {r : ID → ℝ}

def weight : List Index → Quota
  | [] => 1
  | i::w => (box i).price*weight w
def dues (m : Plan) (u : Part) :=
  Quota.unit u.coeff*weight u.vars*(m u.axis).slack
def reserve (m : Plan) : List Part → Quota
  | [] => 0
  | u::s => dues m u+reserve m s

def level (m : Plan) (n : ℕ) (s : List Part) :=
  s.all (fun u => decide ((m u.axis).dist = n))

def Approx (m : Plan) (x y j : ℝ) (r : ID → ℝ) : Prop :=
  ∀ i, |r i-j^(m i).dist*(m i).graph.val x y| ≤ (m i).size j*y^4

theorem weight_bound (hp : Gives p x z) (hx : |x| ≤ 1) (w : List Index) :
    |(w.map p).prod| ≤ (weight w).val := by
  induction w with
  | nil => simp only [weight,List.map_nil,List.prod_nil,abs_one,Quota.val_one,le_refl]
  | cons i w ih =>
    rw [weight,Quota.val_mul,List.map_cons,List.prod_cons,abs_mul,hp.2 i]
    exact mul_le_mul ((box i).bounded hx (hp.1 i)) ih (abs_nonneg _) (Quota.nonneg _)

theorem part_bound (hp : Gives p x z) (hx : |x| ≤ 1) (hy : 0 ≤ y)
    (hy' : y ≤ 1) (hj : 0 < j) (hr : Approx m x y j r) (hv : (m u.axis).dist = n) :
    |u.fee p*r u.axis-j^n*(u.fee p*values m x y u.axis)| ≤ j^n*(dues m u).val := by
  have he := hr u.axis
  rw [Record.size,hv] at he
  have ht := he.trans (mul_le_of_le_one_right
    (mul_nonneg (pow_nonneg hj.le n) (Quota.nonneg _)) (pow_le_one₀ hy hy'))
  rw [mul_left_comm (j^n),← mul_sub,abs_mul,Part.fee,abs_mul,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ u.coeff),dues,Quota.val_mul,Quota.val_mul,Quota.val_unit]
  have hw := mul_le_mul_of_nonneg_left (weight_bound hp hx u.vars)
    (show (0:ℝ) ≤ u.coeff by positivity)
  exact (mul_le_mul hw ht (abs_nonneg _)
    (mul_nonneg (by positivity) (Quota.nonneg _))).trans_eq (by ring)

theorem total_bound (hp : Gives p x z) (hx : |x| ≤ 1) (hy : 0 ≤ y)
    (hy' : y ≤ 1) (hj : 0 < j) (hr : Approx m x y j r) (hv : level m n s) :
    |bill p r s-j^n*bill p (values m x y) s| ≤ j^n*(reserve m s).val := by
  induction s with
  | nil => simp [bill,reserve,Quota.val_zero]
  | cons u s ih =>
    rw [level,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hv
    have hc := ih hv.2
    simp only [bill,List.map_cons,List.sum_cons,mul_add,add_sub_add_comm,reserve,
      Quota.val_add] at hc ⊢
    exact (abs_add_le _ _).trans (add_le_add (part_bound hp hx hy hy' hj hr hv.1) hc)

def limit (m : Plan) (s : List Part) :=
  cap (collect (invoice m s)) + reserve m s

def audit (m : Plan) (n : ℕ) (s : List Part) (v : Quota) :=
  level m n s && accepts (collect (invoice m s)) && (limit m s).le v

theorem achieve (hp : Within p x) (hx : |x| ≤ 1) (hy : 0 ≤ y)
    (hy' : y ≤ 1) (hj : 0 < j) (hr : Approx m x y j r)
    {v : Quota} (ha : audit m n s v) :
    |bill p r s| ≤ j^n*v.val := by
  obtain ⟨z,hz⟩ := hp.gives
  simp only [audit,Bool.and_eq_true] at ha
  have hh := total_bound hz hx hy hy' hj hr ha.1.1
  have hw := (invoice_reads hz m s y).collect.bound hx hy hy' hz.1 ha.1.2
  have hc := Quota.of_le ha.2
  rw [limit,Quota.val_add] at hc
  have h := abs_sub_le (bill p r s) (j^n*bill p (values m x y) s) 0
  rw [sub_zero,sub_zero,abs_mul,abs_of_pos (pow_pos hj n)] at h
  linarith only [h,hh,mul_le_mul_of_nonneg_left hw (pow_nonneg hj.le n),
    mul_le_mul_of_nonneg_left hc (pow_nonneg hj.le n)]

#print axioms achieve

end Market
end
end Landau.Sharp
