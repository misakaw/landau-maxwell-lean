module
public import Sharp.TriMoment28Model
public import Sharp.Digits28UniAxCheck
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Ax
open Digits.Uni.Ax

theorem drift_k1 (q : ℝ) (w : Vars) :
    generator .column q w (indices .k1) = weighted q (features indices w) (coefficients .k1) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r0]

theorem drift_ka (q : ℝ) (w : Vars) :
    generator .column q w (indices .ka) = weighted q (features indices w) (coefficients .ka) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r1]

theorem drift_kd (q : ℝ) (w : Vars) :
    generator .column q w (indices .kd) = weighted q (features indices w) (coefficients .kd) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r2]; ring

theorem drift_kg (q : ℝ) (w : Vars) :
    generator .column q w (indices .kg) = weighted q (features indices w) (coefficients .kg) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r3]; ring

theorem drift_kaa (q : ℝ) (w : Vars) :
    generator .column q w (indices .kaa) = weighted q (features indices w) (coefficients .kaa) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r4]; ring

theorem drift_kad (q : ℝ) (w : Vars) :
    generator .column q w (indices .kad) = weighted q (features indices w) (coefficients .kad) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r5]; ring

theorem drift_kag (q : ℝ) (w : Vars) :
    generator .column q w (indices .kag) = weighted q (features indices w) (coefficients .kag) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r6]; ring

theorem drift_kaj (q : ℝ) (w : Vars) :
    generator .column q w (indices .kaj) = weighted q (features indices w) (coefficients .kaj) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r7]; ring

theorem drift_kbb (q : ℝ) (w : Vars) :
    generator .column q w (indices .kbb) = weighted q (features indices w) (coefficients .kbb) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r8]; ring

theorem drift_kbe (q : ℝ) (w : Vars) :
    generator .column q w (indices .kbe) = weighted q (features indices w) (coefficients .kbe) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r9]; ring

theorem drift_kbh (q : ℝ) (w : Vars) :
    generator .column q w (indices .kbh) = weighted q (features indices w) (coefficients .kbh) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r10]; ring

theorem drift_kcc (q : ℝ) (w : Vars) :
    generator .column q w (indices .kcc) = weighted q (features indices w) (coefficients .kcc) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r11]; ring

theorem drift_kcf (q : ℝ) (w : Vars) :
    generator .column q w (indices .kcf) = weighted q (features indices w) (coefficients .kcf) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r12]; ring

theorem drift_kci (q : ℝ) (w : Vars) :
    generator .column q w (indices .kci) = weighted q (features indices w) (coefficients .kci) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r13]; ring

theorem drift_kdd (q : ℝ) (w : Vars) :
    generator .column q w (indices .kdd) = weighted q (features indices w) (coefficients .kdd) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r14]; ring

theorem drift_kdg (q : ℝ) (w : Vars) :
    generator .column q w (indices .kdg) = weighted q (features indices w) (coefficients .kdg) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r15]; ring

theorem drift_kdj (q : ℝ) (w : Vars) :
    generator .column q w (indices .kdj) = weighted q (features indices w) (coefficients .kdj) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r16]; ring

theorem drift_kee (q : ℝ) (w : Vars) :
    generator .column q w (indices .kee) = weighted q (features indices w) (coefficients .kee) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r17]; ring

theorem drift_keh (q : ℝ) (w : Vars) :
    generator .column q w (indices .keh) = weighted q (features indices w) (coefficients .keh) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r18]; ring

theorem drift_kff (q : ℝ) (w : Vars) :
    generator .column q w (indices .kff) = weighted q (features indices w) (coefficients .kff) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r19]; ring

theorem drift_kfi (q : ℝ) (w : Vars) :
    generator .column q w (indices .kfi) = weighted q (features indices w) (coefficients .kfi) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r20]; ring

theorem drift_kaag (q : ℝ) (w : Vars) :
    generator .column q w (indices .kaag) = weighted q (features indices w) (coefficients .kaag) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r21]; ring

theorem drift_kaaj (q : ℝ) (w : Vars) :
    generator .column q w (indices .kaaj) = weighted q (features indices w) (coefficients .kaaj) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r22]; ring

theorem drift_kabh (q : ℝ) (w : Vars) :
    generator .column q w (indices .kabh) = weighted q (features indices w) (coefficients .kabh) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r23]; ring

theorem drift_kaci (q : ℝ) (w : Vars) :
    generator .column q w (indices .kaci) = weighted q (features indices w) (coefficients .kaci) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r24]; ring

theorem drift_kadg (q : ℝ) (w : Vars) :
    generator .column q w (indices .kadg) = weighted q (features indices w) (coefficients .kadg) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r25]; ring

theorem drift_kadj (q : ℝ) (w : Vars) :
    generator .column q w (indices .kadj) = weighted q (features indices w) (coefficients .kadj) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r26]; ring

theorem drift_kaeh (q : ℝ) (w : Vars) :
    generator .column q w (indices .kaeh) = weighted q (features indices w) (coefficients .kaeh) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r27]; ring

theorem drift_kafi (q : ℝ) (w : Vars) :
    generator .column q w (indices .kafi) = weighted q (features indices w) (coefficients .kafi) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r28]; ring

theorem drift_kbbg (q : ℝ) (w : Vars) :
    generator .column q w (indices .kbbg) = weighted q (features indices w) (coefficients .kbbg) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r29]; ring

theorem drift_kbbj (q : ℝ) (w : Vars) :
    generator .column q w (indices .kbbj) = weighted q (features indices w) (coefficients .kbbj) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r30]; ring

theorem drift_kbck (q : ℝ) (w : Vars) :
    generator .column q w (indices .kbck) = weighted q (features indices w) (coefficients .kbck) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r31]; ring

theorem drift_kbdh (q : ℝ) (w : Vars) :
    generator .column q w (indices .kbdh) = weighted q (features indices w) (coefficients .kbdh) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r32]; ring

theorem drift_kbeg (q : ℝ) (w : Vars) :
    generator .column q w (indices .kbeg) = weighted q (features indices w) (coefficients .kbeg) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r33]; ring

theorem drift_kbej (q : ℝ) (w : Vars) :
    generator .column q w (indices .kbej) = weighted q (features indices w) (coefficients .kbej) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r34]; ring

theorem drift_kbfk (q : ℝ) (w : Vars) :
    generator .column q w (indices .kbfk) = weighted q (features indices w) (coefficients .kbfk) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r35]; ring

theorem drift_kccg (q : ℝ) (w : Vars) :
    generator .column q w (indices .kccg) = weighted q (features indices w) (coefficients .kccg) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r36]; ring

theorem drift_kccj (q : ℝ) (w : Vars) :
    generator .column q w (indices .kccj) = weighted q (features indices w) (coefficients .kccj) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r37]; ring

theorem drift_kcdi (q : ℝ) (w : Vars) :
    generator .column q w (indices .kcdi) = weighted q (features indices w) (coefficients .kcdi) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r38]; ring

theorem drift_kcek (q : ℝ) (w : Vars) :
    generator .column q w (indices .kcek) = weighted q (features indices w) (coefficients .kcek) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r39]; ring

theorem drift_kcfg (q : ℝ) (w : Vars) :
    generator .column q w (indices .kcfg) = weighted q (features indices w) (coefficients .kcfg) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r40]; ring

theorem drift_kcfj (q : ℝ) (w : Vars) :
    generator .column q w (indices .kcfj) = weighted q (features indices w) (coefficients .kcfj) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r41]; ring

theorem drift_kddg (q : ℝ) (w : Vars) :
    generator .column q w (indices .kddg) = weighted q (features indices w) (coefficients .kddg) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r42]; ring

theorem drift_kddj (q : ℝ) (w : Vars) :
    generator .column q w (indices .kddj) = weighted q (features indices w) (coefficients .kddj) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r43]; ring

theorem drift_kdeh (q : ℝ) (w : Vars) :
    generator .column q w (indices .kdeh) = weighted q (features indices w) (coefficients .kdeh) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r44]; ring

theorem drift_kdfi (q : ℝ) (w : Vars) :
    generator .column q w (indices .kdfi) = weighted q (features indices w) (coefficients .kdfi) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r45]; ring

theorem drift_keeg (q : ℝ) (w : Vars) :
    generator .column q w (indices .keeg) = weighted q (features indices w) (coefficients .keeg) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r46]; ring

theorem drift_keej (q : ℝ) (w : Vars) :
    generator .column q w (indices .keej) = weighted q (features indices w) (coefficients .keej) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r47]; ring

theorem drift_kefk (q : ℝ) (w : Vars) :
    generator .column q w (indices .kefk) = weighted q (features indices w) (coefficients .kefk) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r48]; ring

theorem drift_kffg (q : ℝ) (w : Vars) :
    generator .column q w (indices .kffg) = weighted q (features indices w) (coefficients .kffg) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r49]; ring

theorem drift_kffj (q : ℝ) (w : Vars) :
    generator .column q w (indices .kffj) = weighted q (features indices w) (coefficients .kffj) := by
  norm_num [generator,action,noise,variation,mono,indices,coefficients,features,weighted,r50]; ring

end Ax

namespace Ax
open Digits.Uni.Ax

theorem closes (q : ℝ) (w : Vars) (i : Key) :
    generator .column q w (indices i) / 2 = data.system q (features indices w) i := by
  have hr : (data.rate:ℝ) = 2 := by change ((2:ℕ):ℝ) = 2; norm_num
  rw [Table.system,hr]
  change _ = weighted q (features indices w) (coefficients i) / 2
  cases i with
  | k1 => rw [drift_k1]
  | ka => rw [drift_ka]
  | kd => rw [drift_kd]
  | kg => rw [drift_kg]
  | kaa => rw [drift_kaa]
  | kad => rw [drift_kad]
  | kag => rw [drift_kag]
  | kaj => rw [drift_kaj]
  | kbb => rw [drift_kbb]
  | kbe => rw [drift_kbe]
  | kbh => rw [drift_kbh]
  | kcc => rw [drift_kcc]
  | kcf => rw [drift_kcf]
  | kci => rw [drift_kci]
  | kdd => rw [drift_kdd]
  | kdg => rw [drift_kdg]
  | kdj => rw [drift_kdj]
  | kee => rw [drift_kee]
  | keh => rw [drift_keh]
  | kff => rw [drift_kff]
  | kfi => rw [drift_kfi]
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

def model : Model Key where
  mode := .column
  indices := indices
  seed := 0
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

end Ax

end
end Landau.Sharp.TriMoment
