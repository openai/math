module
public import OAI.NumberTheory.RankCircuits.Pas.Axis.Interpolate
public import OAI.NumberTheory.RankCircuits.Pas.Mahler.Bounds
public import OAI.NumberTheory.RankCircuits.Square.RowHt

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open Real Matrix Square

variable {S A : Type*}

def zHeight (P : Matrix S S ℤ) := rowHt (icast ℚ P)

lemma zHeight_nonneg (P : Matrix S S ℤ) : 0 ≤ zHeight P := rowHt_nonneg _

section
variable [Finite S] (P Q : Matrix S S ℤ)

lemma zHeight_neg : zHeight (-P) = zHeight P := by
  have e : icast ℚ (-P) = - icast ℚ P := by ext; simp [icast_apply]
  rw [zHeight,e,rowHt_neg,zHeight]

lemma zHeight_add : zHeight (P+Q) ≤ max (zHeight P) (zHeight Q) + 1 := by
  have e : icast ℚ (P+Q) = icast ℚ P + icast ℚ Q := by ext; simp [icast_apply]
  rw [zHeight,e]
  exact rowHt_add ..

lemma zHeight_zero : zHeight (0 : Matrix S S ℤ) = 0 := by
  have e : icast ℚ (0 : Matrix S S ℤ) = 0 := by ext; simp [icast_apply]
  rw [zHeight,e,rowHt_zero]

lemma zHeight_one [DecidableEq S] : zHeight (1 : Matrix S S ℤ) = 0 := by
  rw [zHeight,icast_one,rowHt_one]

end

section
variable [Fintype S]

lemma zHeight_mul (P Q : Matrix S S ℤ) :
    zHeight (P*Q) ≤ zHeight P + zHeight Q := by
  rw [zHeight,icast_mul]
  exact rowHt_mul ..

lemma zHeight_le {P : Matrix S S ℤ} {r : ℝ} :
    zHeight P ≤ r ↔ 0 ≤ r ∧ ∀ i, (∑ j, |(P i j : ℝ)|) ≤ exp r := by
  simp [zHeight,rowHt_le,icast_apply]

lemma icast_zHeight (K : Type*) [Field K] [NumberField K] (P : Matrix S S ℤ) :
    rowHt (icast K P) = zHeight P :=
  eq_of_forall_ge_iff (fun r => by simp [zHeight_le,rowHt_le,icast_apply])

lemma zHeight_le_of_entry {P : Matrix S S ℤ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i j, |(P i j : ℝ)| ≤ exp r) :
    zHeight P ≤ r + log (Fintype.card S) := by
  cases isEmpty_or_nonempty S
  · simpa [zHeight_le]
  have hc : (1:ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.card_pos
  refine zHeight_le.mpr ⟨add_nonneg hr (log_nonneg hc), fun i => ?_⟩
  apply (Finset.sum_le_sum (fun j _ => h i j)).trans
  rw [exp_add,exp_log (by positivity),mul_comm]
  simp

lemma zHeight_vary [Fintype A] (x : Port S A) (M : S → Matrix A A ℤ)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ s, zHeight (M s) ≤ r) :
    zHeight (x.vary M) ≤ r := by
  refine zHeight_le.mpr ⟨hr, fun s => le_trans (le_of_eq ?_) ((zHeight_le.mp (h s)).2 (x.get s))⟩
  symm
  refine Fintype.sum_of_injective _ (x.put_injective s) _ _ ?_ ?_
  · intro t ht
    rw [x.vary_of_not M (fun h' => ht ⟨_,h'⟩), Int.cast_zero, abs_zero]
  · intro a; rw [x.vary_put]

lemma zHeight_infM [Fintype A] (x : Port S A) (P : Matrix A A ℤ) :
    zHeight (x.infM P) ≤ zHeight P :=
  zHeight_vary _ _ (zHeight_nonneg _) (fun _ => le_rfl)

end

lemma integral_icast (K : Type*) [Field K] (P : Matrix S S ℤ) :
    Integral (icast K P) := by
  intro i j
  rw [icast_apply]
  exact isIntegral_algebraMap

private lemma zh_aux {m : ℕ} {P : Matrix (Fin m) (Fin m) ℤ} (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ i j, |(P i j : ℝ)| ≤ exp r) :
    zHeight P ≤ r+m := by
  refine (zHeight_le_of_entry hr h).trans ?_
  rw [Fintype.card_fin]
  gcongr
  cases m with
  | zero => simp
  | succ n => exact log_le_self (by positivity)

lemma zHeight_diffM (m : ℕ) : zHeight (diffM m) ≤ 2*m :=
  (zh_aux m (by positivity) abs_diffM_le).trans_eq (by ring)

lemma zHeight_pasM (m : ℕ) : zHeight (pasM m) ≤ 3*m := by
  apply (zh_aux ((m:ℝ)*(2+0)) (by positivity) _).trans_eq
  · ring
  intro i j
  exact abs_binM_le le_rfl (fun i : Fin m => i) i (by simp) j

lemma zHeight_shiftM {m : ℕ} {t : ℤ} {s : ℝ} (hs : 0 ≤ s)
    (ht : |(t:ℝ)| ≤ m * exp s) :
    zHeight (shiftM m t) ≤ m * (6+s) := by
  apply (zh_aux (m * (4+(s+1))) (by positivity) _).trans_eq
  · ring
  intro i j
  refine abs_interpM_le (by positivity) _ i ?_ j
  push_cast
  apply (abs_add_le ..).trans
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (i:ℕ)), exp_add]
  apply (add_le_add (show ((i:ℕ):ℝ) ≤ m by exact_mod_cast i.isLt.le) ht).trans
  rw [← mul_one_add]
  gcongr
  nlinarith [one_le_exp hs, add_one_le_exp 1]

end OAI.NumberTheory.RankCircuits.Pas
