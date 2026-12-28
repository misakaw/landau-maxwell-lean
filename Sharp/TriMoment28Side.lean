module
public import Sharp.TriMoment28Model
public import Sharp.Digits28UniSideCheck
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Side
open Digits.Uni.Side

local macro "check_drift" t:ident : tactic => `(tactic|
  (norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,$t:ident] <;> ring))

theorem drift_kaa (q : ℝ) (w : Vars) :
    generator .column q w (indices .kaa) = weighted q (features indices w) (coefficients .kaa) := by
  check_drift r0

theorem drift_kad (q : ℝ) (w : Vars) :
    generator .column q w (indices .kad) = weighted q (features indices w) (coefficients .kad) := by
  check_drift r1

theorem drift_kbb (q : ℝ) (w : Vars) :
    generator .column q w (indices .kbb) = weighted q (features indices w) (coefficients .kbb) := by
  check_drift r2

theorem drift_kbe (q : ℝ) (w : Vars) :
    generator .column q w (indices .kbe) = weighted q (features indices w) (coefficients .kbe) := by
  check_drift r3

theorem drift_kcc (q : ℝ) (w : Vars) :
    generator .column q w (indices .kcc) = weighted q (features indices w) (coefficients .kcc) := by
  check_drift r4

theorem drift_kcf (q : ℝ) (w : Vars) :
    generator .column q w (indices .kcf) = weighted q (features indices w) (coefficients .kcf) := by
  check_drift r5

theorem drift_kdd (q : ℝ) (w : Vars) :
    generator .column q w (indices .kdd) = weighted q (features indices w) (coefficients .kdd) := by
  check_drift r6

theorem drift_kee (q : ℝ) (w : Vars) :
    generator .column q w (indices .kee) = weighted q (features indices w) (coefficients .kee) := by
  check_drift r7

theorem drift_kff (q : ℝ) (w : Vars) :
    generator .column q w (indices .kff) = weighted q (features indices w) (coefficients .kff) := by
  check_drift r8

theorem drift_kaag (q : ℝ) (w : Vars) :
    generator .column q w (indices .kaag) = weighted q (features indices w) (coefficients .kaag) := by
  check_drift r9

theorem drift_kaaj (q : ℝ) (w : Vars) :
    generator .column q w (indices .kaaj) = weighted q (features indices w) (coefficients .kaaj) := by
  check_drift r10

theorem drift_kabh (q : ℝ) (w : Vars) :
    generator .column q w (indices .kabh) = weighted q (features indices w) (coefficients .kabh) := by
  check_drift r11

theorem drift_kaci (q : ℝ) (w : Vars) :
    generator .column q w (indices .kaci) = weighted q (features indices w) (coefficients .kaci) := by
  check_drift r12

theorem drift_kadg (q : ℝ) (w : Vars) :
    generator .column q w (indices .kadg) = weighted q (features indices w) (coefficients .kadg) := by
  check_drift r13

theorem drift_kadj (q : ℝ) (w : Vars) :
    generator .column q w (indices .kadj) = weighted q (features indices w) (coefficients .kadj) := by
  check_drift r14

theorem drift_kaeh (q : ℝ) (w : Vars) :
    generator .column q w (indices .kaeh) = weighted q (features indices w) (coefficients .kaeh) := by
  check_drift r15

theorem drift_kafi (q : ℝ) (w : Vars) :
    generator .column q w (indices .kafi) = weighted q (features indices w) (coefficients .kafi) := by
  check_drift r16

theorem drift_kbbg (q : ℝ) (w : Vars) :
    generator .column q w (indices .kbbg) = weighted q (features indices w) (coefficients .kbbg) := by
  check_drift r17

theorem drift_kbbj (q : ℝ) (w : Vars) :
    generator .column q w (indices .kbbj) = weighted q (features indices w) (coefficients .kbbj) := by
  check_drift r18

theorem drift_kbck (q : ℝ) (w : Vars) :
    generator .column q w (indices .kbck) = weighted q (features indices w) (coefficients .kbck) := by
  check_drift r19

theorem drift_kbdh (q : ℝ) (w : Vars) :
    generator .column q w (indices .kbdh) = weighted q (features indices w) (coefficients .kbdh) := by
  check_drift r20

theorem drift_kbeg (q : ℝ) (w : Vars) :
    generator .column q w (indices .kbeg) = weighted q (features indices w) (coefficients .kbeg) := by
  check_drift r21

theorem drift_kbej (q : ℝ) (w : Vars) :
    generator .column q w (indices .kbej) = weighted q (features indices w) (coefficients .kbej) := by
  check_drift r22

theorem drift_kbfk (q : ℝ) (w : Vars) :
    generator .column q w (indices .kbfk) = weighted q (features indices w) (coefficients .kbfk) := by
  check_drift r23

theorem drift_kccg (q : ℝ) (w : Vars) :
    generator .column q w (indices .kccg) = weighted q (features indices w) (coefficients .kccg) := by
  check_drift r24

theorem drift_kccj (q : ℝ) (w : Vars) :
    generator .column q w (indices .kccj) = weighted q (features indices w) (coefficients .kccj) := by
  check_drift r25

theorem drift_kcdi (q : ℝ) (w : Vars) :
    generator .column q w (indices .kcdi) = weighted q (features indices w) (coefficients .kcdi) := by
  check_drift r26

theorem drift_kcek (q : ℝ) (w : Vars) :
    generator .column q w (indices .kcek) = weighted q (features indices w) (coefficients .kcek) := by
  check_drift r27

theorem drift_kcfg (q : ℝ) (w : Vars) :
    generator .column q w (indices .kcfg) = weighted q (features indices w) (coefficients .kcfg) := by
  check_drift r28

theorem drift_kcfj (q : ℝ) (w : Vars) :
    generator .column q w (indices .kcfj) = weighted q (features indices w) (coefficients .kcfj) := by
  check_drift r29

theorem drift_kddg (q : ℝ) (w : Vars) :
    generator .column q w (indices .kddg) = weighted q (features indices w) (coefficients .kddg) := by
  check_drift r30

theorem drift_kddj (q : ℝ) (w : Vars) :
    generator .column q w (indices .kddj) = weighted q (features indices w) (coefficients .kddj) := by
  check_drift r31

theorem drift_kdeh (q : ℝ) (w : Vars) :
    generator .column q w (indices .kdeh) = weighted q (features indices w) (coefficients .kdeh) := by
  check_drift r32

theorem drift_kdfi (q : ℝ) (w : Vars) :
    generator .column q w (indices .kdfi) = weighted q (features indices w) (coefficients .kdfi) := by
  check_drift r33

theorem drift_keeg (q : ℝ) (w : Vars) :
    generator .column q w (indices .keeg) = weighted q (features indices w) (coefficients .keeg) := by
  check_drift r34

theorem drift_keej (q : ℝ) (w : Vars) :
    generator .column q w (indices .keej) = weighted q (features indices w) (coefficients .keej) := by
  check_drift r35

theorem drift_kefk (q : ℝ) (w : Vars) :
    generator .column q w (indices .kefk) = weighted q (features indices w) (coefficients .kefk) := by
  check_drift r36

theorem drift_kffg (q : ℝ) (w : Vars) :
    generator .column q w (indices .kffg) = weighted q (features indices w) (coefficients .kffg) := by
  check_drift r37

theorem drift_kffj (q : ℝ) (w : Vars) :
    generator .column q w (indices .kffj) = weighted q (features indices w) (coefficients .kffj) := by
  check_drift r38

theorem drift_kaaaa (q : ℝ) (w : Vars) :
    generator .column q w (indices .kaaaa) = weighted q (features indices w) (coefficients .kaaaa) := by
  check_drift r39

theorem drift_kaabb (q : ℝ) (w : Vars) :
    generator .column q w (indices .kaabb) = weighted q (features indices w) (coefficients .kaabb) := by
  check_drift r40

theorem drift_kaacc (q : ℝ) (w : Vars) :
    generator .column q w (indices .kaacc) = weighted q (features indices w) (coefficients .kaacc) := by
  check_drift r41

theorem drift_kbbbb (q : ℝ) (w : Vars) :
    generator .column q w (indices .kbbbb) = weighted q (features indices w) (coefficients .kbbbb) := by
  check_drift r42

theorem drift_kbbcc (q : ℝ) (w : Vars) :
    generator .column q w (indices .kbbcc) = weighted q (features indices w) (coefficients .kbbcc) := by
  check_drift r43

theorem drift_kcccc (q : ℝ) (w : Vars) :
    generator .column q w (indices .kcccc) = weighted q (features indices w) (coefficients .kcccc) := by
  check_drift r44

end Side

namespace Side
open Digits.Uni.Side

theorem closes (q : ℝ) (w : Vars) (i : Key) :
    generator .column q w (indices i) / 2 = data.system q (features indices w) i := by
  have hr : (data.rate:ℝ) = 2 := by change ((2:ℕ):ℝ) = 2; norm_num
  rw [Table.system,hr]
  change _ = weighted q (features indices w) (coefficients i) / 2
  cases i with
  | kaa => rw [drift_kaa]
  | kad => rw [drift_kad]
  | kbb => rw [drift_kbb]
  | kbe => rw [drift_kbe]
  | kcc => rw [drift_kcc]
  | kcf => rw [drift_kcf]
  | kdd => rw [drift_kdd]
  | kee => rw [drift_kee]
  | kff => rw [drift_kff]
  | kaag => rw [drift_kaag]
  | kaaj => rw [drift_kaaj]
  | kabh => rw [drift_kabh]
  | kaci => rw [drift_kaci]
  | kadg => rw [drift_kadg]
  | kadj => rw [drift_kadj]
  | kaeh => rw [drift_kaeh]
  | kafi => rw [drift_kafi]
  | kbbg => rw [drift_kbbg]
  | kbbj => rw [drift_kbbj]
  | kbck => rw [drift_kbck]
  | kbdh => rw [drift_kbdh]
  | kbeg => rw [drift_kbeg]
  | kbej => rw [drift_kbej]
  | kbfk => rw [drift_kbfk]
  | kccg => rw [drift_kccg]
  | kccj => rw [drift_kccj]
  | kcdi => rw [drift_kcdi]
  | kcek => rw [drift_kcek]
  | kcfg => rw [drift_kcfg]
  | kcfj => rw [drift_kcfj]
  | kddg => rw [drift_kddg]
  | kddj => rw [drift_kddj]
  | kdeh => rw [drift_kdeh]
  | kdfi => rw [drift_kdfi]
  | keeg => rw [drift_keeg]
  | keej => rw [drift_keej]
  | kefk => rw [drift_kefk]
  | kffg => rw [drift_kffg]
  | kffj => rw [drift_kffj]
  | kaaaa => rw [drift_kaaaa]
  | kaabb => rw [drift_kaabb]
  | kaacc => rw [drift_kaacc]
  | kbbbb => rw [drift_kbbbb]
  | kbbcc => rw [drift_kbbcc]
  | kcccc => rw [drift_kcccc]

def model : Model Key where
  mode := .column
  indices := indices
  seed := 1
  table := data
  length := by intro i; cases i <;> decide
  range := by
    have h : ∀ i, (indices i).all (· < 11) = true := by intro i; cases i <;> rfl
    intro i j hj
    exact of_decide_eq_true (List.all_eq_true.mp (h i) j hj)
  initial := by intro i; rw [starts,features,mono_seed]; rfl
  ode := equations
  closes := closes

#print axioms model

end Side

end
end Landau.Sharp.TriMoment
