module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Fixed

/-!
# Unary search, bounded quantifiers, Fin

Partly adapted from OAI.NumberTheory.Transcendence.Eff.DataOps.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Polytime

universe u
variable {s : Shape}

/-- To get a Nat, give a bound and decide when to stop (promise). -/
theorem recoverNat :
    CanPT (ALLP n : ℕ, Little n ⟶ₚ
      (INPUTP i : ℕ, ALLP _ : i ≤ n, Get (i = n)) ⟶ₚ Get n) := by
  pt_intro n h stop
  pt_obtain m hm := h
  pt_via min m n
  · pt_apply iterPT m ℕ (fun i => min i n)
    · pt
    · rw [Nat.zero_min]; pt
    · pt_intro i _ _
      pt_cases e : min i n = n
      · pt_apply stop _ (min_le_right ..)
        pt
      · pt_via min i n
        · pt
        · omega
      · pt_via min i n + 1
        · pt
        · omega
    · pt_intro i _
      pt_apply short_nat
      pt_apply little_le _ i pt_arrow (min_le_left ..)
      pt
  · omega

theorem can_nat_find_partial :
    CanPT (ALLP (p : ℕ → Prop) [DecidablePred p] (h : ∃ n, p n),
      Little (Nat.find h) ⟶ₚ
      (INPUTP k, ALLP _ : k ≤ Nat.find h, Get (p k)) ⟶ₚ
      Get (Nat.find h)) := by
  pt_intro p _ h _ _
  pt_apply recoverNat
  · pt
  · pt_intro i hi
    pt_via p i
    · pt
    · exact propext ⟨fun h' => le_antisymm hi (Nat.find_min' h h'), by rintro rfl; exact Nat.find_spec h⟩

/-- Bounded search. -/
theorem searchNat :
    CanPT (ALLP (b : ℕ) (p : (k : ℕ) → k < b → Prop) (_ : ∃ k h, p k h),
      Little b ⟶ₚ (INPUTP k, ALLP h, Get (p k h)) ⟶ₚ
        FINDP k, ∃ h, p k h) := by
  classical
  pt_intro b p ex _ check
  have lt := (Nat.find_spec ex).choose
  pt_use Nat.find ex
  · pt_apply can_nat_find_partial
    · pt_apply little_le _ b pt_arrow lt.le
      pt
    · pt_intro k hk
      rw [exists_prop_of_true (hk.trans_lt lt)]
      pt_apply check
      pt
  · exact Nat.find_spec ex

@[pt_rule] theorem short_bool :
    CanPT (ALLP b : Bool, ShortP b) := by
  pt_intro b
  pt_change ShortP b.toNat
  pt_apply short_nat
  pt_use 1
  · pt
  · cases b <;> decide

@[pt_rule] theorem short_prop :
    CanPT (ALLP p : Prop, ShortP p) := by
  pt_intro p
  pt_change ShortP (@decide p (Classical.propDecidable _))
  pt

@[pt_rule] theorem can_forall_lt :
    CanPT (INPUTP n : ℕ, ALLP p : (k : ℕ) → k < n → Prop,
      (INPUTP k, ALLP h, Get (p k h)) ⟶ₚ Get (∀ k h, p k h)) := by
  pt_intro n p test
  let v (i : ℕ) := ∀ k, k < i → ∀ h, p k h
  pt_via v n
  · pt_apply iterPT n Prop v
    · pt
    · pt_true
      intro k h; omega

    · pt_intro i hi _
      pt_via v i ∧ p i hi
      · pt
      · unfold v; rw [Nat.forall_lt_succ_right]; simp [hi]
    · pt
  · simp [v]

@[pt_rule] theorem can_forall_le :
    CanPT (INPUTP n : ℕ, ALLP p : (k : ℕ) → k ≤ n → Prop,
      (INPUTP k, ALLP h, Get (p k h)) ⟶ₚ Get (∀ k h, p k h)) := by
  pt_intro n p _
  pt_via ∀ k (_ : k < n+1), p k (by omega)
  · pt
  · exact propext ⟨fun a k h => a k (by omega), fun a k _ => a k _⟩

@[pt_rule] theorem can_exists_lt_proof :
    CanPT (INPUTP n : ℕ, ALLP p : (k : ℕ) → k < n → Prop,
      (INPUTP k, ALLP h, Get (p k h)) ⟶ₚ Get (∃ k h, p k h)) := by
  pt_intro n p _
  pt_via ¬ ∀ k h, ¬ p k h
  · pt
  · simp

@[pt_rule] theorem can_exists_le_proof :
    CanPT (INPUTP n : ℕ, ALLP p : (k : ℕ) → k ≤ n → Prop,
      (INPUTP k, ALLP h, Get (p k h)) ⟶ₚ Get (∃ k h, p k h)) := by
  pt_intro n p _
  pt_via ¬ ∀ k h, ¬ p k h
  · pt
  · simp

@[pt_rule] theorem can_exists_lt :
    CanPT (INPUTP n : ℕ, ALLP p : ℕ → Prop,
      (INPUTP k, ALLP _ : k < n, Get (p k)) ⟶ₚ Get (∃ k < n, p k)) := by
  pt_intro n p _
  pt_via ∃ k, ∃ _ : k < n, p k
  · pt
  · simp

@[pt_rule] theorem can_exists_le :
    CanPT (INPUTP n : ℕ, ALLP p : ℕ → Prop,
      (INPUTP k, ALLP _ : k ≤ n, Get (p k)) ⟶ₚ Get (∃ k ≤ n, p k)) := by
  pt_intro n p _
  pt_via ∃ k, ∃ _ : k ≤ n, p k
  · pt
  · simp

@[pt_rule] theorem can_nat_findGreatest :
    CanPT (INPUTP n : ℕ, ALLP (p : ℕ → Prop) [DecidablePred p],
      (INPUTP k : ℕ, ALLP _ : k ≤ n, Get (p k)) ⟶ₚ Get (Nat.findGreatest p n)) := by
  pt_intro n p _ _
  pt_apply iterPT n ℕ (Nat.findGreatest p)
  · pt
  · rw [Nat.findGreatest]; pt
  · pt_intro i _ _
    have : i+1 ≤ n := by omega
    rw [Nat.findGreatest]
    pt
  · pt_intro i _
    pt_apply short_nat
    pt_apply little_le _ i pt_arrow (Nat.findGreatest_le _)
    pt

@[pt_rule] theorem nat_div : CanPT (ApplyP₂ (fun a b : ℕ => a / b)) := by
  pt_intro a b
  pt_cases h : b = 0
  · pt
  · rw [h,Nat.div_zero]; pt
  pt_apply recoverNat
  · pt_apply little_le _ a pt_arrow (Nat.div_le_self ..)
    pt
  · pt_intro i _
    rw [eq_comm,Nat.div_eq_iff (Nat.pos_of_ne_zero h)]
    pt

@[pt_rule] theorem nat_mod : CanPT (ApplyP₂ (fun a b : ℕ => a % b)) := by
  pt_intro a b
  rw [Nat.mod_eq_sub_mul_div]
  pt

@[pt_rule] theorem nat_dvd : CanPT (ApplyP₂ (fun a b : ℕ => a ∣ b)) := by
  pt_intro a b
  rw [Nat.dvd_iff_mod_eq_zero]
  pt

@[pt_rule] theorem pt_ge :
    CanPT (ALLP (α : Type u) [LE α] (x y : α), Get (x ≤ y) ⟶ₚ Get (y ≥ x)) := by
  pt_intro _ _ x y _
  pt_change Get (x ≤ y)
  pt

@[pt_rule] theorem pt_gt :
    CanPT (ALLP (α : Type u) [LT α] (x y : α), Get (x < y) ⟶ₚ Get (y > x)) := by
  pt_intro _ _ x y _
  pt_change Get (x < y)
  pt

universe v w z

@[expose] def ApplyP₃ {α : Sort u} {β : α → Sort v} {γ : ∀ x, β x → Sort w}
    {δ : ∀ x y, γ x y → Sort z} [PRep α] [∀ x, PRep (β x)]
    [∀ x y, PRep (γ x y)] [∀ x y z, PRep (δ x y z)] (f : ∀ x y z, δ x y z) :=
  INPUTP (x : α) (y : β x) (z : γ x y), Get (f x y z)

@[pt_rule] theorem splitOn_nat :
    CanPT (INPUTP n : ℕ, ALLP A : PTask s,
      eCase (ALLP _ : n = 0, A) ⟶ₚ
      eCase (INPUTP k : ℕ, ALLP _ : n = k.succ, A) ⟶ₚ
      splitOnE n A) := by
  pt_intro n A z s
  pt_change A
  pt_cases h : n = 0
  · pt
  · pt_apply z h
  · pt_apply s (n - 1) (by omega)
    pt

/-! ### Fin -/

@[pt_rule] theorem can_fin_mk : CanPT (ALLP n, ApplyP₂ (@Fin.mk n)) := by
  pt_intro n x _
  pt_change Get x
  pt

@[pt_rule] theorem can_fin_val : CanPT (ALLP n, ApplyP (@Fin.val n)) := by
  pt_intro n x
  pt_change Get x
  pt

@[pt_rule] theorem can_fin_zero : CanPT (ALLP (n : ℕ) [NeZero n], Get (0 : Fin n)) := by
  pt_intro n _
  pt_rep
  rw [Fin.val_zero]
  pt

@[pt_rule] theorem can_fin_ofNat :
    CanPT (INPUTP n : ℕ, ALLP [NeZero n], ApplyP (Fin.ofNat n)) := by
  pt (unfoldVal := Fin.ofNat)

@[pt_rule] theorem can_fin_num :
    CanPT (INPUTP n : ℕ, ALLP [NeZero n], INPUTP k, Get (OfNat.ofNat k : Fin n)) := by
  pt_intro n _ k
  pt_change Get (Fin.ofNat n k)
  pt

@[pt_rule] theorem can_fin_eq : CanPT (ALLP n, EqP (Fin n)) := by
  pt_intro n i j
  rw [Fin.ext_iff]
  pt

@[pt_rule] theorem can_fin_lt : CanPT (ALLP n, ApplyP₂ (fun i j : Fin n => i < j)) := by
  pt_intro n i j
  pt_change Get (i.val < j.val)
  pt

@[pt_rule] theorem can_fin_le : CanPT (ALLP n, ApplyP₂ (fun i j : Fin n => i ≤ j)) := by
  pt_intro n i j
  pt_change Get (i.val ≤ j.val)
  pt

@[pt_rule] theorem splitOn_fin :
    CanPT (ALLP n, INPUTP i : Fin n, ALLP A : PTask s,
      eCase (INPUTP x, ALLP (h : x < n) (_ : i = ⟨x,h⟩), A) ⟶ₚ
      splitOnE i A) := by
  pt_intro n i A k
  pt_change A
  pt_apply k i.val i.isLt rfl
  pt

@[pt_rule] theorem can_fin_succ : CanPT (ALLP n, ApplyP (@Fin.succ n)) := by
  pt (unfoldVal := Fin.succ)

@[pt_rule] theorem can_fin_castLE : CanPT (ALLP n m, ApplyP₂ (@Fin.castLE n m)) := by
  pt (unfoldVal := Fin.castLE)

@[pt_rule] theorem can_fin_cast : CanPT (ALLP n m, ApplyP₂ (@Fin.cast n m)) := by
  pt (unfoldVal := Fin.cast)

@[pt_rule] theorem can_fin_castAdd : CanPT (ALLP n m, ApplyP (@Fin.castAdd n m)) := by
  pt (unfoldVal := Fin.castAdd)

@[pt_rule] theorem can_fin_castSucc : CanPT (ALLP n, ApplyP (@Fin.castSucc n)) := by
  pt (unfoldVal := Fin.castSucc)

@[pt_rule] theorem can_fin_addNat : CanPT (ALLP n, ApplyP₂ (@Fin.addNat n)) := by
  pt (unfoldVal := Fin.addNat)

@[pt_rule] theorem can_fin_natAdd : CanPT (ALLP n, ApplyP₂ (@Fin.natAdd n)) := by
  pt (unfoldVal := Fin.natAdd)

@[pt_rule] theorem can_fin_subNat : CanPT (ALLP n, ApplyP₃ (@Fin.subNat n)) := by
  pt (unfoldVal := Fin.subNat)

@[pt_rule] theorem can_fin_pred : CanPT (ALLP n, ApplyP₂ (@Fin.pred n)) := by
  pt (unfoldVal := Fin.pred)

@[pt_rule] theorem can_fin_castLT : CanPT (ALLP n m, ApplyP₂ (@Fin.castLT n m)) := by
  pt (unfoldVal := Fin.castLT)

@[pt_rule] theorem can_fin_castPred : CanPT (ALLP n, ApplyP₂ (@Fin.castPred n)) := by
  pt (unfoldVal := Fin.castPred)

@[pt_rule] theorem can_fin_succAbove : CanPT (ALLP n, ApplyP₂ (@Fin.succAbove n)) := by
  pt (unfoldVal := Fin.succAbove)

@[pt_rule] theorem can_fin_predAbove : CanPT (ALLP n, ApplyP₂ (@Fin.predAbove n)) := by
  pt (unfoldVal := Fin.predAbove)

@[pt_rule] theorem can_fin_rev : CanPT (INPUTP n, ApplyP (@Fin.rev n)) := by
  pt (unfoldVal := Fin.rev)

@[pt_rule] theorem can_fin_last : CanPT (INPUTP n, Get (@Fin.last n)) := by
  pt (unfoldVal := Fin.last)

@[pt_rule] theorem can_fin_add :
    CanPT (INPUTP n, ApplyP₂ (fun i j : Fin n => i + j)) := by
  pt_intro n i j
  pt_change Get ((i.val + j.val) % n)
  pt

@[pt_rule] theorem can_fin_sub :
    CanPT (INPUTP n, ApplyP₂ (fun i j : Fin n => i - j)) := by
  pt_intro n i j
  pt_change Get ((n - j.val + i.val) % n)
  pt

@[pt_rule] theorem can_fin_mul :
    CanPT (INPUTP n, ApplyP₂ (fun i j : Fin n => i * j)) := by
  pt_intro n i j
  pt_change Get ((i.val * j.val) % n)
  pt

@[pt_rule] theorem can_fin_mod :
    CanPT (ALLP n, ApplyP₂ (fun i j : Fin n => i % j)) := by
  pt_intro n i j
  pt_change Get (i.val % j.val)
  pt

@[pt_rule] theorem can_fin_div :
    CanPT (ALLP n, ApplyP₂ (fun i j : Fin n => i / j)) := by
  pt_intro n i j
  pt_change Get (i.val / j.val)
  pt

@[pt_rule] theorem can_fin_neg :
    CanPT (INPUTP n, ApplyP (fun i : Fin n => -i)) := by
  pt_intro n i
  pt_change Get ((n - i.val) % n)
  pt

@[pt_rule] theorem can_fin_elim0 :
    CanPT (ALLP (α : Type u) [PRep α], ApplyP (@Fin.elim0 α)) := by
  pt_intro α _ i
  pt_abort
  exact Fin.elim0 i

@[pt_rule] theorem can_forall_fin :
    CanPT (INPUTP n, ALLP p : Fin n → Prop, ApplyP p ⟶ₚ Get (∀ i, p i)) := by
  pt_intro n p _
  pt_via ∀ x (h : x < n), p ⟨x,h⟩
  · pt
  · exact propext ⟨fun a i => a i i.isLt, fun a _ _ => a _⟩

@[pt_rule] theorem can_exists_fin :
    CanPT (INPUTP n, ALLP p : Fin n → Prop, ApplyP p ⟶ₚ Get (∃ i, p i)) := by
  pt_intro n p _
  pt_via ¬ ∀ i, ¬ p i
  · pt
  · simp

/-- Fin boundedness from domain. -/
@[pt_rule] theorem short_fin :
    CanPT (ALLP (n : ℕ) (i : Fin n), Little n ⟶ₚ ShortP i) := by
  pt_intro n i _
  pt_change ShortP i.val
  pt_apply short_nat
  pt_apply little_le _ n pt_arrow i.isLt.le
  pt

@[pt_rule low] theorem compact_fin :
    CanPT (ALLP n : ℕ, CompactP (Fin n)) := by
  pt_intro n i
  pt_change ShortP i.val
  pt

@[pt_rule] theorem fin_staticHigh :
    CanPT (ALLP n : ℕ, Static n ⟶ₚ StaticHigh (Fin n)) := by pt!

theorem fin_static :
    CanPT (ALLP n : ℕ, Static n ⟶ₚ INPUTP i : Fin n, Static i) := by
  pt_intro n _ i
  pt_destruct! i with [a ha]
  pt_have : Static a
  · pt_apply static_fixed
    · pt
    · pt_apply fixed_le _ n pt_arrow ha.le
      pt
  pt!

end OAI.NumberTheory.Transcendence.PeriodRelations.Polytime
