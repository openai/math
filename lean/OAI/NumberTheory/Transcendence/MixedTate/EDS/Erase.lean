module

public import OAI.NumberTheory.Transcendence.MixedTate.EDS.Decode

/-!
# Forgetting the last b
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.EDS.T

open CharTwo

variable {k : Type*} [Field k]
local notation "ℬ" => T k Bool
local notation "a" => X k false
local notation "b" => X k true
variable {P Q : T k Bool} {r q : ℕ}

/-- Kill words with a b. -/
def clearB : ℬ →ₐ[k] ℬ := assign a 0

@[simp] lemma clearB_a : clearB a = a := assign_A ..
@[simp] lemma clearB_b : clearB b = 0 := assign_B ..

lemma clearB_word (w) : clearB (W k w) = if cb w = 0 then W k w else 0 := by
  induction w with
  | nil => simp [W_nil]
  | cons i w ih =>
    cases i
    · rw [W_cons,map_mul,clearB_a,ih,cb_a]; split <;> simp
    · simp [W_cons]

lemma clearB_eq (P : ℬ) : clearB P = part (fun w => cb w = 0) P := by
  induction P using induct with
  | word => rw [clearB_word,part_W]
  | _ => simp [*]

lemma clearB_zero (h : On (fun w => 0 < cb w) P) : clearB P = 0 := by
  rw [clearB_eq]; exact h.part_zero (fun _ => ne_of_gt)

/-! ## Erasure -/

def eraseWord : List Bool → ℬ
  | [] => 0
  | false::w => a * eraseWord w
  | true::w => b * eraseWord w + clearB (W k w)

/-- Erase last b; zero if none. -/
def erase : ℬ →ₗ[k] ℬ := lift eraseWord

lemma erase_word (w) : erase (W k w) = eraseWord w := lift_W _ _

@[simp] lemma erase_one : erase (1 : ℬ) = 0 := erase_word []

lemma erase_A (P) : erase (a*P) = a * erase P := by
  induction P using induct with
  | word => rw [← W_cons,erase_word,eraseWord,erase_word]
  | _ => simp [*,mul_add]

lemma erase_B (P) : erase (b*P) = b * erase P + clearB P := by
  induction P using induct with
  | word => rw [← W_cons,erase_word,eraseWord,erase_word]
  | add => simp only [mul_add,map_add, *]; rw [add_add_add_comm]
  | _ => simp [*,smul_add]

lemma erase_mul (P Q : ℬ) :
    erase (P * Q) = P * erase Q + erase P * clearB Q := by
  induction P using induct_left with
  | letter i => cases i <;> simp [*,mul_assoc,erase_A,erase_B,mul_add,add_mul,add_assoc]
  | add => simp only [add_mul,map_add, *]; rw [add_add_add_comm]
  | _ => simp [*,smul_add]

@[simp] lemma erase_a : erase a = 0 := by simpa using erase_A (1 : ℬ)
@[simp] lemma erase_b : erase b = 1 := by simpa using erase_B (1 : ℬ)

@[simp] lemma erase_right_a (P) : erase (P * a) = erase P * a := by rw [erase_mul]; simp
@[simp] lemma erase_right_b (P) : erase (P * b) = P := by rw [erase_mul]; simp

@[simp] lemma erase_right_J (P : ℬ) : erase (P * J) = 0 := by
  simp only [J,Ring.lie_def,mul_sub,← mul_assoc,map_sub,erase_right_a,erase_right_b,sub_self]

@[elab_as_elim] lemma induct_right {α : Type*} {motive : T k α → Prop} (P : T k α)
    (one : motive 1)
    (letter : ∀ P i, motive P → motive (P * X k i))
    (add : ∀ P Q, motive P → motive Q → motive (P+Q))
    (smul : ∀ c : k, ∀ P, motive P → motive (c • P)) :
    motive P := by
  refine induct P ?_ (by simpa using smul 0 1 one) add smul
  intro w
  induction w using List.reverseRecOn with
  | nil => exact one
  | append_singleton _ _ ih => rw [W_append]; exact letter _ _ ih

lemma erase_counts (w) :
    On (fun v => ca v = ca w ∧ cb v + 1 = cb w) (erase (W k w)) := by
  induction w using List.reverseRecOn with
  | nil => rw [W_nil, erase_one]; exact On.zero
  | append_singleton w i ih =>
    rw [W_append,← X]
    cases i
    · rw [erase_right_a]; exact ih.right _ (by simp)
    · rw [erase_right_b]; exact On.word (by simp)

lemma Count.erased (h : Count r P) : Count r (erase P) :=
  h.image _ (fun _ hw => (erase_counts _).mono (fun _ hv => hv.1.trans hw))

lemma Counts.erased (h : Counts r q P) : Counts r (q-1) (erase P) :=
  h.image _ (by rintro w ⟨rfl,rfl⟩; exact (erase_counts w).mono (by intros; omega))

lemma rho_erase (P : ℬ) : rho (erase P) = erase (rho P) := by
  induction P using induct_right with
  | letter _ i => cases i <;> simp [*,mul_add]
  | _ => simp [*]

lemma erase_sigma (P : ℬ) :
    erase (sigma P) = sigma (erase P) + erase (sigma (erase P)) := by
  induction P using induct_right with
  | letter _ i ih =>
    cases i
    · rw [map_mul sigma,sigma_a,erase_right_a,erase_right_a,
          map_mul sigma,sigma_a,erase_right_a,ih,add_mul]
    · simp [mul_add]
  | add _ _ i j =>
    simp only [map_add,i,j]
    rw [add_add_add_comm]
  | _ => simp [*,smul_add]

lemma fixed_erase_sigma (h : rho (erase P) = erase P) :
    rho (erase (sigma P)) = erase (sigma P) := by
  rw [erase_sigma,map_add,rho_sigma,h,rho_erase,rho_sigma,h]

/-! ## Augmentation (total coefficient) -/

def total : ℬ →ₐ[k] k := assign 1 1

@[simp] lemma total_a : total a = 1 := assign_A ..
@[simp] lemma total_b : total b = 1 := assign_B ..

lemma total_erase (P : ℬ) :
    total (erase P) = total P - total (clearB P) := by
  induction P using induct_right with
  | letter _ i => cases i <;> simp [*]
  | add => simp only [map_add, *]; abel
  | _ => simp [*,mul_sub]

variable [CharP k 2]

lemma total_sigma (P : ℬ) :
    total (sigma P) = total (clearB P) :=
  agree_AB (total.comp sigma) (total.comp clearB) (by simp) (by simp) P

lemma total_erase_sigma (P : ℬ) :
    total (erase (sigma P)) = total (erase P) := by
  rw [total_erase,total_erase,← total_sigma, sigma_sigma, total_sigma]
  simp [add_comm]

omit [CharP k 2] in
@[simp] lemma total_word (w) : total (W k w) = 1 := by
  induction w with
  | nil => rw [W_nil,map_one]
  | cons i => cases i <;> simp [W_cons, *]

lemma total_rho_word (w) :
    total (rho (W k w)) = if ca w = 0 then 1 else 0 := by
  induction w with
  | nil => simp [W_nil]
  | cons i => cases i <;> simp [W_cons, *]

lemma Count.total_fixed (h : Count r P) (hr : 0 < r) (hf : rho P = P) :
    total P = 0 := by
  rw [← hf]
  clear hf
  induction h using On.induct with
  | word => rw [total_rho_word, ite_eq_right (by omega)]
  | _ => simp [*]

end OAI.NumberTheory.Transcendence.MixedTate.EDS.T
