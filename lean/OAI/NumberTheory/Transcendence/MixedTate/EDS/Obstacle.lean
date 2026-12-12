module

public import OAI.NumberTheory.Transcendence.MixedTate.EDS.Turn
public import OAI.NumberTheory.Transcendence.MixedTate.EDS.Cut

/-!
# The translation obstruction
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

variable [CharP k 2]

/-! ## Leading-gap triangularity -/

def flipGap (j : ℕ) : ℬ →ₐ[k] ℬ :=
  if j%2 = 0 then AlgHom.id _ _ else sigma

omit [CharP k 2] in
lemma flipGap_two (j) : flipGap (k := k) (j+2) = flipGap j := by simp [flipGap]

lemma M_block (j P) :
    ∃ Q, M (a^(j+1) * (b*P)) =
      a^(j+1) * (b * flipGap (j+1) (M P)) + a^j * (b * Q) := by
  induction j using Nat.twoStepInduction with
  | zero =>
    exact ⟨0, by simp [M_AB,flipGap]⟩
  | one =>
    obtain ⟨Q,hQ⟩ := M_AAB P
    exact ⟨Q, by simpa [flipGap,pow_two,mul_assoc] using hQ⟩
  | more j ih _ =>
    obtain ⟨Q,hQ⟩ := ih
    have e (R) :
        M (a^(j+2+1) * R) = a*(a*M (a^(j+1)*R)) := by
      simp only [pow_succ',mul_assoc,M_AAA]
    use Q
    rw [e,hQ,flipGap_two (j+1),mul_add,mul_add]
    simp only [pow_succ',mul_assoc]

lemma M_powA (j : ℕ) : M (a^j) = a^j := by
  induction j <;> simp [M_one,pow_succ,M_right_a, *]

lemma M_powB (j : ℕ) : M (b^j) = b^j := by
  induction j <;> simp [M_one,pow_succ',M_B, *]

lemma clear_M (P : ℬ) : clearB (M P) = clearB P := by
  induction P using induct with
  | word w =>
    rcases word_cases w with ⟨_,rfl⟩|⟨j,v,rfl⟩
    · rw [W_replicate,M_powA]
    rw [W_block]
    cases j with
    | zero => simp [M_B]
    | succ j =>
      obtain ⟨_,e⟩ := M_block j (W k v)
      rw [e]; simp
  | _ => simp [*]

variable {j : ℕ}

lemma Cap.top_M (h : Cap j P) : cut j (M P) = flipGap j (M (cut j P)) := by
  have h' := h.allowed; clear h
  induction h' using On.induct with
  | word w hw =>
    rcases word_cases w with ⟨_,rfl⟩|⟨l,v,rfl⟩
    · rw [W_replicate,M_powA]; simp
    rw [W_block,cut_block]
    have h := hw _ _ rfl
    cases l with
    | zero => cases j <;> simp [M_B,flipGap]
    | succ l =>
      obtain ⟨_,e⟩ := M_block l (W k v)
      rw [e,map_add,cut_block,cut_block,ite_eq_right (show j ≠ l by omega)]
      split
      · subst j; simp
      · simp
  | _ => simp [*]

lemma Cap.M_cap (h : Cap j P) : Cap j (M P) := by
  intro l hl
  rw [(h.mono hl.le).top_M,h l hl,map_zero,map_zero]

/-! ## Auxiliary operator on prefixes -/

def liftM : ℬ →ₗ[k] ℬ :=
  erase.comp (M.comp (LinearMap.mulRight _ b))

lemma liftM_def (P : ℬ) : liftM P = erase (M (P*b)) := rfl

lemma liftM_one : liftM (1 : ℬ) = 1 := by
  have h : M b = b := by simpa using M_powB (k := k) 1
  simp [liftM_def,h]

lemma liftM_right_a (P) :
    liftM (P*a) = liftM P * a := by
  rw [liftM_def,mul_assoc,show a*b=J+b*a by simp [J_eq],mul_add,
      ← mul_assoc P b a,map_add,M_right_J,M_right_a,map_add,erase_right_J,
      zero_add,erase_right_a,liftM_def]

lemma liftM_left_b (P) : liftM (b*P) = b * liftM P := by
  rw [liftM_def,mul_assoc,M_B,erase_B,clear_M,map_mul clearB,clearB_b,mul_zero,add_zero,liftM_def]

lemma M_erase (P : ℬ) : erase (M P) = liftM (erase P) := by
  induction P using induct_right with
  | one => simp [M_one]
  | letter P i ih =>
    cases i
    · rw [M_right_a,erase_right_a,ih,erase_right_a,liftM_right_a]
    · rw [erase_right_b,liftM_def]
  | _ => simp [*]

lemma Count.lifted (h : Count r P) : Count r (liftM P) :=
  ((show Count r (P*b) from h.right _ (by simp)).moved).erased

/-- Boundary identity. On inputs containing b, the output total
is captured at the zero gap. -/
lemma total_liftM (h : On (fun w => 0 < cb w) P) :
    total (cut 0 (liftM P)) = total (liftM P) := by
  induction h using On.induct with
  | word w hw =>
    cases w with
    | nil => simp at hw
    | cons i v =>
      rw [W_cons]
      cases i with
      | true => rw [liftM_left_b,cut_B_zero,map_mul total,total_b,one_mul]
      | false =>
        rw [liftM_def,total_erase,clear_M,map_mul clearB,clearB_b,mul_zero,map_zero,sub_zero,
          cut_erase]
        cases v with
        | nil => simp at hw
        | cons i' w =>
          rw [W_cons,mul_assoc,mul_assoc]
          cases i'
          · have z : clearB (W k w) = 0 := by
              simp at hw
              rw [clearB_word,ite_eq_right hw.ne']
            rw [M_AA,cut_A_zero,map_mul total,total_sigma,clear_M,D_mul]
            simp [z]
          · rw [M_AB,cut_A_zero,map_mul total,map_mul total,total_sigma,clear_M]
            simp
  | _ => simp [*]

lemma Cap.lifted (h : Cap j P) (hc : On (fun w => 0 < cb w) P) :
    Cap j (liftM P) :=
  (h.rightB hc).M_cap.erased

lemma Cap.top_liftM (h : Cap j P) (hc : On (fun w => 0 < cb w) P) :
    cut j (liftM P) = erase (flipGap j (M (cut j P * b))) := by
  rw [liftM_def,cut_erase,(h.rightB hc).top_M,cut_right_b j hc]

lemma Cap.descend_fixed (h : Cap j P) (hc : On (fun w => 0 < cb w) P)
    (hf : rho (liftM P) = liftM P) :
    rho (liftM (cut j P)) = liftM (cut j P) := by
  have g := (h.lifted hc).fixed_top hf
  rw [h.top_liftM hc,flipGap] at g
  split at g
  · exact g
  · rw [liftM_def]
    simpa using fixed_erase_sigma g

lemma Cap.descend_total (h : Cap j P) (hc : On (fun w => 0 < cb w) P) :
    total (liftM (cut j P)) = total (cut j (liftM P)) := by
  rw [h.top_liftM hc,flipGap]
  split
  · rfl
  · rw [total_erase_sigma,liftM_def]

lemma liftM_powA (n : ℕ) : liftM (a^n) = a^n := by
  induction n <;> simp [liftM_one,pow_succ,liftM_right_a, *]

lemma liftM_powB (n : ℕ) : liftM (b^n) = b^n := by
  induction n <;> simp [liftM_one,pow_succ',liftM_left_b, *]

lemma pureA_zero (h : Counts r 0 P) (ht : total (liftM P) = 0) : P = 0 := by
  obtain ⟨c,rfl⟩ := h.onlyA
  simp [liftM_powA] at ht
  simp [ht]

lemma pureB_zero (h : Counts 0 q P) (ht : total (liftM P) = 0) : P = 0 := by
  obtain ⟨c,rfl⟩ := h.onlyB
  simp [liftM_powB] at ht
  simp [ht]

/-- Obstruction theorem. -/
lemma obstacle (h : Counts r q P) (hr : 0 < r)
    (hf : rho (liftM P) = liftM P) : P = 0 := by
  induction q generalizing P r with
  | zero =>
    exact pureA_zero h (h.ca'.lifted.total_fixed hr hf)
  | succ q ih =>
    by_contra hn
    have hc : On (fun w => 0 < cb w) P := h.mono (by intros; omega)
    obtain ⟨j,hj,cap,hnj⟩ := h.last hn
    apply hnj
    rcases hj.lt_or_eq with lt | rfl
    · -- A smaller obstruction for the top cut.
      exact ih (h.after j) (by omega) (cap.descend_fixed hc hf)
    · -- Endpoint case: the edge identity forces the pure-b cut to vanish.
      have lead := h.after j
      rw [Nat.sub_self] at lead
      have H := h.ca'.lifted
      exact pureB_zero lead (by
        rw [cap.descend_total hc,H.edges hf,total_liftM hc,H.total_fixed hr hf])

/-- If we move and still have Lie, last-b erasure is forced to be
zero in the input. -/
lemma erase_null (h : Counts r q P) (hr : 0 < r) (hg : IsLie (M P)) :
    erase P = 0 := by
  by_cases eq : q = 0
  · subst q
    obtain ⟨c,rfl⟩ := h.onlyA
    have aux (i : ℕ) : erase (a^i) = 0 := by
      induction i <;> simp [pow_succ, *]
    simp [aux]
  have hz : clearB (M P) = 0 := by
    rw [clear_M]
    exact clearB_zero (h.mono (by intros; omega))
  have hf : rho (M P) = M P := by
    apply hg.fixed
    simpa [clearB_eq] using congrArg (coeff [false]) hz
  exact obstacle h.erased hr (by rw [← M_erase,rho_erase,hf])

end OAI.NumberTheory.Transcendence.MixedTate.EDS.T
