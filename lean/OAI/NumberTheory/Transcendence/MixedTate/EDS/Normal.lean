module

public import OAI.NumberTheory.Transcendence.MixedTate.EDS.Obstacle
public import OAI.NumberTheory.Transcendence.MixedTate.EDS.Eliminate

/-!
# Normal form forced in top a-count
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

lemma coeff_last {α : Type*} [DecidableEq α] (P : T k α) (i j : α) (w) :
    (P * X k i) (w ++ [j]) = if i = j then P w else 0 := by
  rw [← test_delta,test_right,test_delta]
  split <;> simp

def reverse {α : Type*} : T k α →ₗ[k] T k α := lift (fun w => W k w.reverse)

lemma reverse_word {α : Type*} (w : List α) :
    reverse (W k w) = W k w.reverse := lift_W _ _

lemma reverse_X {α : Type*} (i : α) : reverse (X k i) = X k i := reverse_word [i]

lemma reverse_mul {α : Type*} (P Q : T k α) :
    reverse (P * Q) = reverse Q * reverse P := by
  induction P using induct with
  | word =>
    induction Q using induct with
    | word => rw [← W_append,reverse_word,List.reverse_append,W_append,reverse_word,reverse_word]
    | _ => simp [*,mul_add,add_mul]
  | _ => simp [*,mul_add,add_mul]

lemma coeff_reverse {α : Type*} (P : T k α) (w) :
    reverse P w = P w.reverse := by
  classical
  induction P using induct with
  | word => simp [reverse_word,List.reverse_eq_iff]
  | _ => simp [*]

def endZero : T k ℕ →ₗ[k] T k ℕ :=
  reverse.comp ((res 0).comp reverse)

lemma coeff_endZero (U : T k ℕ) (w) :
    endZero U w = U (w ++ [0]) := by simp [endZero,coeff_reverse]

lemma erase_right_adB (P : ℬ) (i) :
    erase (P * adB i) = if i = 0 then P else 0 := by
  induction i generalizing P with
  | zero => exact erase_right_b P
  | succ i ih =>
    rw [adB,Ring.lie_def,mul_sub,← mul_assoc,← mul_assoc,map_sub,
      erase_right_a,ih,ih]
    cases i <;> simp

lemma erase_elim (U : T k ℕ) : erase (elim U) = elim (endZero U) := by
  induction U using induct_right with
  | one =>
    have : endZero (1 : T k ℕ) = 0 := by ext; simp [coeff_endZero]
    rw [this,map_zero,map_one,erase_one]
  | letter U i =>
    have : endZero (U * X k i) = if i = 0 then U else 0 := by
      ext w; rw [coeff_endZero,coeff_last]; split <;> simp
    rw [this,map_mul,elim_X,erase_right_adB]
    split <;> simp
  | _ => simp [*]

variable [CharP k 2]

lemma IsLie.reverse_eq {α : Type*} {P : T k α} (h : IsLie P) : reverse P = P := by
  induction h with
  | ad _ _ ih => rw [br,map_add,reverse_mul,reverse_mul,reverse_X,ih,add_comm]
  | letter => exact reverse_X _
  | _ => simp [*]

lemma IsLie.elim_positive [Infinite k] {U : T k ℕ} (h : IsLie U)
    (hz : erase (elim U) = 0) : On (fun w => 0 ∉ w) U := by
  rw [erase_elim] at hz
  refine h.prim.omit_letter (fun v => ?_)
  rw [← h.reverse_eq,coeff_reverse,List.reverse_cons,← coeff_endZero,elim_zero hz]; rfl

def toAJ : ℕ → ℬ
  | 0 => a
  | i+1 => ⁅b,toAJ i⁆

omit [CharP k 2] in
lemma toAJ_sound (i : ℕ) :
    IsLie (toAJ (k := k) i) ∧ assign (k := k) J a (toAJ i) = adB (i+1) := by
  induction i with
  | zero => exact ⟨.letter _,assign_A ..⟩
  | succ i ih =>
    rw [toAJ,map_bracket,assign_B,ih.2]
    exact ⟨ih.1.ad _,rfl⟩

/-- Once erasure vanishes, a Lie polynomial can only use b
through its bracket with a. -/
lemma IsLie.normal [Infinite k] (h : IsLie P) (hz : erase P = 0) :
    ∃ V : ℬ, IsLie V ∧ assign (k := k) J a V = P := by
  obtain ⟨U,g,e⟩ := elimination h
  have pos := g.elim_positive (by
    rw [← e] at hz
    simpa using hz)
  let f : T k ℕ →ₐ[k] ℬ := subLetters fun i => toAJ (i-1)
  have gv : IsLie (f U) :=
    g.map f (by intro i; unfold f; rw [subLetters_X]; exact (toAJ_sound _).1)
  have sound : assign J a (f U) = elim U := by
    refine pos.agree (((assign J a).comp f).toLinearMap) elim.toLinearMap (fun w hw => ?_)
    change assign J a (f _) = elim _
    induction w with
    | nil => simp [W_nil]
    | cons i w ih =>
      cases i with
      | zero => simp at hw
      | succ i =>
        rw [W_cons,map_mul,map_mul,map_mul,ih (by simpa using hw)]
        simp [f,(toAJ_sound _).2]
  exact ⟨f U + P [false] • b, gv.add (.smul _ (.letter _)), by
    rw [map_add,map_smul,assign_B,sound,e]⟩

/-- If decoding gives Lie polynomials both before and after
translation, we have an explicit description back in the source. -/
theorem normal_form [Infinite k] (hr : 0 < r)
    (hc : Counts r q P)
    (h : IsLie (decode 0 P)) (g : IsLie (decode 0 (sigma P))) :
    ∃ V : ℬ, IsLie V ∧ assign (k := k) (a*b) a V = P := by
  have pos : decode 0 (sigma P) [true] = 0 :=
    hc.ca'.sigma_map.decoder.off (by simp [hr.ne])
  have ok : IsLie (M (decode 0 P)) := by
    have fix : sigma (decode 0 (sigma P)) = _ := g.fixed pos
    rw [M_def,N_decode,fix]
    exact g.turned
  have len : Homog (r+q) P := hc.mono (by intro _ e; rw [length_eq_counts,e.1,e.2])
  have c : Counts r q (decode 0 P) :=
    (hc.ca'.decoder.and (len.decoder 0)).mono (by intro; rw [length_eq_counts]; omega)
  obtain ⟨V,v,e⟩ := h.normal (erase_null c hr ok)
  exact ⟨_,v,decode_inj 0 (by rw [decoded_code,e])⟩

end OAI.NumberTheory.Transcendence.MixedTate.EDS.T
