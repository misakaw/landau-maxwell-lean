module
public import Sharp.Deficit29BarrierSmooth
public import Sharp.Crate29Balance
public import Sharp.Crate29Derivative
public import Sharp.Splice29Course
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Crate

/-- A strict row budget along the cubic trial path closes the endpoint
estimate for every finite splice course. -/
theorem deficit29_course_endpoint_bound
    {q : ℕ} {x j S : ℝ} {c : ℝ → Sill.Data} {b : Bool}
    {z : Splice.ID → Record} {m : ℝ → Splice.ID → ℝ}
    (_hj : j = (q:ℝ)⁻¹) (hj0 : 0 < j) (hS : 0 < S)
    (hc : Sill.Smooth c) (hm : Splice.Course q c b m)
    (ht : ∀ i, (z i).test)
    (h0 : ∀ i, (z i).trial x j S 0 = Splice.source b i)
    (hd : ∀ r, r ∈ Ioc (0:ℝ) 1 → ∀ i,
      |Splice.applyRow q (c r) (trial z x j S r) (Splice.active b i) -
          (z i).rate x j S r / r| +
        ((Splice.active b i).map (carry z j S r q (c r))).sum <
          (z i).size j * S^4 * (((z i).time + 4 : ℕ) : ℝ) *
            r^((z i).time + 3)) :
    ∀ i, |m 1 i - j^(z i).dist * (z i).graph.val x S| ≤
      (z i).size j * S^4 := by
  classical
  obtain ⟨M,hrow⟩ := deficit29_splice_row_abs_bound_exists q c
    (fun i => Splice.active b i) hc
  let p : Splice.ID → ℕ := fun i => (z i).time
  let w : Splice.ID → ℝ := fun i => (z i).size j
  let err : Splice.ID → ℝ → ℝ := fun i r => m r i - trial z x j S r i
  have hw : ∀ i, 0 < w i := by
    intro i
    exact (z i).positive (ht i) hj0
  have hecont : ∀ i, ContinuousOn (err i) (Icc (0:ℝ) 1) := by
    intro i
    have hmc : ContinuousOn (fun r => m r i) (Icc (0:ℝ) 1) := by
      intro r hr
      exact (hm.flow r hr i).continuousAt.continuousWithinAt
    have htc : ContinuousOn (trial z x j S · i) (Icc (0:ℝ) 1) := by
      exact (Record.continuous (z i) x j S).continuousOn
    exact hmc.sub htc
  have hezero : ∀ i, err i 0 = 0 := by
    intro i
    have hs := congrFun hm.start i
    calc
      err i 0 = m 0 i - (z i).trial x j S 0 := by rfl
      _ = Splice.source b i - Splice.source b i := by rw [hs, h0 i]
      _ = 0 := sub_self _
  have hbudget : ∀ r, r ∈ Ioc (0:ℝ) 1 → ∀ i,
      |(Splice.applyRow q (c r) (trial z x j S r) (Splice.active b i) -
          (z i).rate x j S r / r)| +
        deficit29EdgeRowPoly 3 S q c p w (fun i => Splice.active b i) r i <
          w i * S^4 * (((p i + 4 : ℕ) : ℝ)) * r^(p i + 3) := by
    intro r hr i
    have hh := hd r hr i
    have hcarry : ((Splice.active b i).map (carry z j S r q (c r))).sum =
        deficit29EdgeRowPoly 3 S q c p w (fun i => Splice.active b i) r i := by
      have hlist : ∀ l : List (Splice.Edge Splice.ID),
          (l.map (carry z j S r q (c r))).sum =
            (l.map (fun e => |e.val q (c r)| *
              (w e.dst * S^4 * r^(p e.dst+4)))).sum := by
        intro l
        induction l with
        | nil => simp
        | cons e l ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [ih]
          have heq : carry z j S r q (c r) e =
              |e.val q (c r)| * (w e.dst * S^4 * r^(p e.dst+4)) := by
            simp [Crate.carry, w, p, Record.size]
            ring
          rw [heq]
      simpa [deficit29EdgeRowPoly] using hlist (Splice.active b i)
    rw [hcarry] at hh
    simpa [w,p,Nat.cast_add] using hh
  have hode : ∀ i r, r ∈ Ioc (0:ℝ) 1 →
      HasDerivAt (err i)
        (Splice.applyRow q (c r) (fun k => err k r) (Splice.active b i) +
          (Splice.applyRow q (c r) (trial z x j S r) (Splice.active b i) -
            (z i).rate x j S r/r)) r := by
    intro i r hr
    have hm' := hm.flow r ⟨le_of_lt hr.1,hr.2⟩ i
    have ht' := Record.derivative (z i) x j S hr.1
    have hdif := hm'.sub ht'
    have hsplit : m r =
        (fun k => err k r) + trial z x j S r := by
      funext k
      simp [err, trial]
    have hrow : Splice.applyRow q (c r) (fun k => m r k) (Splice.active b i) =
        Splice.applyRow q (c r) (fun k => err k r) (Splice.active b i) +
          Splice.applyRow q (c r) (trial z x j S r) (Splice.active b i) := by
      rw [hsplit, Splice.add_row]
    convert hdif using 1
    · rfl
    · nlinarith [hrow]
  have hbase : ∀ eps, 0 < eps → ∀ i r, r ∈ Icc (0:ℝ) 1 →
      |err i r| ≤ w i * S^4 * r^(p i+4) + eps * Real.exp (M*r) := by
    intro eps heps i r hr
    exact deficit29_splice_raw_epsilon_barrier
      (by norm_num : (0:ℝ) < 1) 3 S eps M hS heps
      q c (fun i => Splice.active b i) p err
      (fun r i => Splice.applyRow q (c r) (trial z x j S r) (Splice.active b i) -
        (z i).rate x j S r/r) w hecont hezero hw hrow hbudget hode i r hr
  intro i
  by_contra hnot
  have hgap :
      (z i).size j * S^4 < |m 1 i - j^(z i).dist * (z i).graph.val x S| :=
    lt_of_not_ge hnot
  let eps : ℝ :=
    (|m 1 i - j^(z i).dist * (z i).graph.val x S| - (z i).size j*S^4) /
      (2 * Real.exp M)
  have heps : 0 < eps := by
    dsimp [eps]
    positivity
  have hfinal := hbase eps heps i 1 ⟨by norm_num,by norm_num⟩
  have htrial1 : trial z x j S 1 i =
      j^(z i).dist * (z i).graph.val x S := by
    simp [trial,Record.trial]
  have : |m 1 i - j^(z i).dist * (z i).graph.val x S| ≤
      (z i).size j*S^4 + eps*Real.exp M := by
    simpa [err, trial, Record.trial, p, w, htrial1] using hfinal
  dsimp [eps] at this
  have he : 0 < Real.exp M := Real.exp_pos _
  have hmul :
      ((|m 1 i - j^(z i).dist * (z i).graph.val x S| -
          (z i).size j*S^4) / (2 * Real.exp M)) * Real.exp M =
        (|m 1 i - j^(z i).dist * (z i).graph.val x S| -
          (z i).size j*S^4) / 2 := by
    field_simp [ne_of_gt he]
  rw [hmul] at this
  linarith

end Crate
end
end Landau.Sharp
