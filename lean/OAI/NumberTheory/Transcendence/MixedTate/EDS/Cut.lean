module

public import OAI.NumberTheory.Transcendence.MixedTate.EDS.Erase

/-!
# Leading-gap cuts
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

/-- Cut before first b: keep only words with i initial a's and at
least one b, erase through the first b. -/
def cut : ℕ → ℬ →ₗ[k] ℬ
  | 0 => res true
  | i+1 => (cut i).comp (res false)

/-- Word with specified gap. -/
def block (j : ℕ) (v : List Bool) := List.replicate j false ++ true::v

lemma word_cases (w : List Bool) :
    (∃ j, w = List.replicate j false) ∨ ∃ j v, w = block j v := by
  induction w with
  | nil => exact Or.inl ⟨0,rfl⟩
  | cons i w ih =>
    cases i
    · rcases ih with ⟨j,rfl⟩|⟨j,v,rfl⟩
      · exact Or.inl ⟨j+1, by rw [List.replicate_succ]⟩
      · exact Or.inr ⟨j+1,v,by simp [block,List.replicate_succ]⟩
    · exact Or.inr ⟨0,w,rfl⟩

lemma W_block (j v) : W k (block j v) = a^j * (b * W k v) := by
  rw [block,W_append,W_cons,W_replicate]

@[simp] lemma ca_replicate (j) : ca (List.replicate j false) = j := by simp [ca]

@[simp] lemma cb_replicate (j) : cb (List.replicate j false) = 0 := by simp [cb,List.count_replicate]

@[simp] lemma ca_block (j v) : ca (block j v) = j + ca v := by simp [block]

@[simp] lemma cb_block (j v) : cb (block j v) = cb v + 1 := by simp [block]

lemma coeff_cut (i) (P : ℬ) (v) :
    cut i P v = P (block i v) := by
  induction i generalizing P with
  | zero => exact coeff_res _ _ _
  | succ => simp [cut, *, block, List.replicate_succ]

@[simp] lemma cut_one (i) : cut i (1 : ℬ) = 0 := by
  ext; simp [coeff_cut,block]

@[simp] lemma cut_A_zero (P) : cut 0 (a * P) = 0 := by simp [cut]
@[simp] lemma cut_A_succ (i P) : cut (i+1) (a * P) = cut i P := by simp [cut]
@[simp] lemma cut_B_zero (P) : cut 0 (b * P) = P := by simp [cut]
@[simp] lemma cut_B_succ (i P) : cut (i+1) (b * P) = 0 := by simp [cut]

lemma cut_block (i j P) :
    cut i (a^j * (b * P)) = if i = j then P else 0 := by
  induction j generalizing i with
  | zero => cases i <;> simp
  | succ => cases i <;> simp [pow_succ',mul_assoc, *]

@[simp] lemma cut_pure (i j) : cut i (a^j) = 0 := by
  induction j generalizing i with
  | zero => simp
  | succ => cases i <;> simp [pow_succ', *]

lemma Counts.after (h : Counts r (q+1) P) (i) :
    Counts (r-i) q (cut i P) := by
  intro v hv
  rw [coeff_cut] at hv
  have g := h _ hv
  simp at g
  exact ⟨by omega,g.2⟩

lemma cut_right_b (i) (h : On (fun w => 0 < cb w) P) :
    cut i (P * b) = cut i P * b := by
  induction h using On.induct with
  | word w hw =>
    rcases word_cases w with ⟨_,rfl⟩|⟨j,_,rfl⟩
    · simp at hw
    rw [W_block,cut_block,mul_assoc,mul_assoc,cut_block]
    split <;> simp
  | _ => simp [*,add_mul]

lemma cut_clearB (i) (P : ℬ) :
    cut i (clearB P) = 0 := by
  ext; simp [coeff_cut,clearB_eq]

lemma cut_erase (i) (P : ℬ) : cut i (erase P) = erase (cut i P) := by
  induction P using induct_left generalizing i with
  | letter j =>
    cases i <;> cases j <;> simp [erase_A,erase_B, *,cut_clearB]
  | _ => simp [*]

/-- Only cuts at gaps up to j can see anything. -/
def Cap (j : ℕ) (P : ℬ) := ∀ i, j < i → cut i P = 0

def Allowed (j : ℕ) (w : List Bool) := ∀ l v, w = block l v → l ≤ j

variable {i j : ℕ}

lemma Cap.allowed (h : Cap j P) : On (Allowed j) P := by
  rintro w hw l v rfl
  by_contra! hn
  exact hw (by rw [← coeff_cut,h l hn]; rfl)

lemma Cap.mono (h : Cap j P) (hle : j ≤ i) : Cap i P :=
  fun _ g => h _ (hle.trans_lt g)

lemma Cap.erased (h : Cap j P) : Cap j (erase P) :=
  fun _ g => by rw [cut_erase,h _ g,map_zero]

lemma Cap.rightB (h : Cap j P) (hc : On (fun w => 0 < cb w) P) : Cap j (P*b) :=
  fun _ g => by rw [cut_right_b _ hc,h _ g,zero_mul]

lemma Count.cap (h : Count r P) : Cap r P := by
  intro i hi
  ext v
  rw [coeff_cut]
  exact h.off (by rw [ca_block]; omega)

/-- A last nonzero cut. -/
lemma Counts.last (h : Counts r (q+1) P) (hn : P ≠ 0) :
    ∃ j, j ≤ r ∧ Cap j P ∧ cut j P ≠ 0 := by
  have go (i) (hi : Cap i P) : ∃ j, j ≤ i ∧ Cap j P ∧ cut j P ≠ 0 := by
    induction i with
    | zero =>
      refine ⟨0,le_rfl,hi,?_⟩
      obtain ⟨w,hw⟩ := has_coeff hn
      rcases word_cases w with ⟨_,rfl⟩|⟨j,v,rfl⟩
      · simpa using (h _ hw).2
      obtain rfl : j = 0 := Nat.eq_zero_of_le_zero (hi.allowed _ hw _ _ rfl)
      intro e
      exact hw (by rw [← coeff_cut,e]; rfl)
    | succ i ih =>
      by_cases e : cut (i+1) P = 0
      · have : Cap i P := by
          intro j hj
          by_cases e' : j = i+1
          · rwa [e']
          · exact hi _ (by omega)
        obtain ⟨_,hj,g⟩ := ih this
        exact ⟨_, Nat.le_succ_of_le hj,g⟩
      · exact ⟨_,le_rfl,hi,e⟩
  exact go _ h.ca'.cap

lemma cut_rho_pure (i j) : cut i (rho (a^j)) = 0 := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',map_mul,rho_a,add_mul,one_mul,map_add,ih]
    cases i <;> simp only [cut_A_zero,cut_A_succ,ih,add_zero]

lemma cut_rho_block (hle : j ≤ i) (P) :
    cut i (rho (a^j * (b * P))) = if i = j then rho P else 0 := by
  induction j generalizing i with
  | zero => cases i <;> simp
  | succ j ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [pow_succ',mul_assoc,map_mul,rho_a,add_mul,one_mul,map_add,cut_A_succ,
          ih (by omega),ih (by omega),ite_eq_right (show i+1 ≠ j by omega)]
      simp

lemma Cap.rho_top (h : Cap i P) : cut i (rho P) = rho (cut i P) := by
  refine h.allowed.agree ((cut i).comp rho.toLinearMap) (rho.toLinearMap.comp (cut i)) ?_
  intro w hw
  change cut i (rho _) = rho (cut i _)
  rcases word_cases w with ⟨_,rfl⟩|⟨_,_,rfl⟩
  · rw [W_replicate,cut_rho_pure,cut_pure,map_zero]
  · rw [W_block,cut_rho_block (hw _ _ rfl),cut_block]
    split <;> simp

lemma Cap.fixed_top (h : Cap i P) (hf : rho P = P) : rho (cut i P) = cut i P := by
  rw [← h.rho_top,hf]

lemma cut_zero_rho_block (j P) :
    cut 0 (rho (a^j*(b*P))) = rho P := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_assoc,map_mul,rho_a,add_mul,one_mul,map_add,
        cut_A_zero,zero_add,ih]

lemma Count.edges [CharP k 2] (h : Count r P) (hf : rho P = P) :
    total (cut r P) = total (cut 0 P) := by
  conv => rhs; rw [← hf]
  clear hf
  induction h using On.induct with
  | word w hw =>
    rcases word_cases w with ⟨_,rfl⟩|⟨_,_,rfl⟩
    · rw [W_replicate,cut_pure,cut_rho_pure]
    · subst r
      rw [W_block,cut_block,cut_zero_rho_block,total_rho_word]
      simp [apply_ite total]
  | _ => simp [*]

end OAI.NumberTheory.Transcendence.MixedTate.EDS.T
