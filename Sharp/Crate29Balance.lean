module
public import Sharp.Crate29Valid
@[expose] public section
namespace Landau.Sharp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Crate

open Splice (ID Edge Letter letter applyRow)
open Sill (Data)
open Digits
variable {x y r j S : ℝ} {d : Data}
variable {q : ℕ} {s t : Record} {z : Plan} {e : Edge ID}

def trial (z : Plan) (x j S r : ℝ) : ID → ℝ := fun i => (z i).trial x j S r

def carry (z : Plan) (j S r : ℝ) (q : ℕ) (d : Data) (e : Edge ID) :=
  |e.val q d| *(z e.dst).size j*S^4*r^((z e.dst).time+4)

theorem flow_identity (hj : j = (q:ℝ)⁻¹) (hr : 0 < r) {l : List (Edge ID)}
    (hl : l.all fun e => connect s (z e.dst) e) (d : Data) (x S : ℝ) :
    r * applyRow q d (trial z x j S r) l =
      j^s.dist*r^s.time * flow z j r d x (S*r) s l := by
  induction l with
  | nil => simp [Splice.applyRow,flow]
  | cons e l ih =>
    rw [List.all_cons,Bool.and_eq_true] at hl
    have he := transition hr hl.1 hj d
    rw [Splice.cons_row,mul_add,ih hl.2]
    change r * (e.val q d * (z e.dst).trial x j S r) + _ =
      _ * (income j r d x (S*r) s (z e.dst) e + flow z j r d x (S*r) s l)
    rw [mul_add (j^s.dist*r^s.time)]
    simp only [Record.trial,income]
    linear_combination (z e.dst).graph.val x (S*r)*he

theorem carry_identity (hj : j = (q:ℝ)⁻¹) (hj₀ : 0 < j) (hr : 0 < r)
    (hc : connect s (z e.dst) e) (d : Data) (S : ℝ) :
    r*carry z j S r q d e =
      j^s.dist*r^s.time*(cost j r d s (z e.dst) e * (S*r)^4) := by
  have he := congrArg abs (transition hr hc hj d)
  simp only [abs_mul,abs_pow,abs_of_pos hr,abs_of_pos hj₀] at he
  rw [carry,Record.size,cost,pow_add,mul_pow]
  linear_combination (z e.dst).slack.val*S^4*r^4*he

theorem debit_identity (hj : j = (q:ℝ)⁻¹) (hj₀ : 0 < j) (hr : 0 < r) {l : List (Edge ID)}
    (hl : l.all fun e => connect s (z e.dst) e) (d : Data) (S : ℝ) :
    r * (l.map (carry z j S r q d)).sum =
      j^s.dist*r^s.time * (debit z j r d s l * (S*r)^4) := by
  induction l with
  | nil => simp [debit]
  | cons e l ih =>
    rw [List.all_cons,Bool.and_eq_true] at hl
    rw [List.map_cons,List.sum_cons,mul_add,carry_identity hj hj₀ hr hl.1,ih hl.2]
    simp only [debit,List.map_cons,List.sum_cons,add_mul,mul_add]

theorem Chart.row_bound (h : Chart j x (S*r) r d) (hy : 0 < S*r)
    (hj : j = (q:ℝ)⁻¹) (ht : ∀ i, (z i).test) {l : List (Edge ID)} (hc : valid z s l) :
    |applyRow q d (trial z x j S r) l - s.rate x j S r/r| +
      (l.map (carry z j S r q d)).sum <
      s.size j*S^4*(s.time+4:ℕ)*r^(s.time+3) := by
  have h₀ := h.time
  have h₁ := h.pos
  have ha : l.all (fun e => connect s (z e.dst) e) :=
    (Bool.and_eq_true_iff.mp hc).1
  have hf := flow_identity hj h₀ ha d x S
  have hw := debit_identity hj h₁ h₀ ha d S
  have hm := mul_lt_mul_of_pos_left (h.valid_bound hy ht hc)
    (show 0 < j^s.dist*r^s.time by positivity)
  apply (mul_lt_mul_iff_right₀ h₀).mp
  have hv (a : ℝ) : r*|a| = |r*a| := by rw [abs_mul,abs_of_pos h₀]
  rw [mul_add,hv (applyRow _ _ _ _ - _),mul_sub,hf,
    mul_div_cancel₀ _ h₀.ne',hw,Record.rate,← mul_sub,abs_mul,
    abs_of_pos (show 0 < j^s.dist*r^s.time by positivity),← mul_add]
  apply hm.trans_eq
  rw [Record.size,mul_pow,pow_add]
  ring

#print axioms Chart.row_bound

end Crate
end
end Landau.Sharp
