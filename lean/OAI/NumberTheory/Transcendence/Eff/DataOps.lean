module

public import OAI.NumberTheory.Transcendence.Eff.Basic
public meta import Lean.Meta.Tactic.Delta

/-!
# Computation with options, sums, natural numbers and Fin

More basics for `eff` (see Tactic.lean, Basic.lean).
-/

public section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

namespace Tactic

open Lean Meta Elab Lean.Elab.Tactic in
/-- Delta-expand listed declarations plus all matchers in an algorithm task.
For nonrecursive definitions by pattern matching on simple data types,
this can allow `eff` to work directly. -/
elab &"eff_expand" names:(ppSpace colGt ident)* : tactic => do
  let cs ← names.mapM fun stx => realizeGlobalConstNoOverloadWithInfo stx
  let env ← getEnv
  liftMetaTactic' fun g => do
    let g ← g.change (← instantiateMVars (← g.getType))
    g.deltaTarget (fun n => cs.contains n || isMatcherCore env n)

end Tactic

/-! ### Option -/

@[effect] theorem can_none :
    Can (ALL (α : Type u) [ERep α], getE (@none α)) := by
  eff_intro α _
  eff_split
  · eff_change getE false; eff
  · eff_intro h
    eff_abort
    cases h

@[effect] theorem can_some :
    Can (ALL (α : Type u) [ERep α], getE (@some α)) := by
  eff_intro α _ x
  eff_split
  · eff_change getE true; eff
  · eff_intro _
    eff_change getE x
    eff

@[effect] theorem can_option_isSome :
    Can (ALL (α : Type u) [ERep α], getE (@Option.isSome α)) := by
  eff_intro α _ (x,h)
  eff_apply h eff_fst

@[effect] theorem can_option_get :
    Can (ALL (α : Type u) [ERep α], getE (@Option.get α)) := by
  eff_intro α _ (x,h) p
  eff_apply h eff_snd p

@[effect] theorem splitOn_option :
    Can (ALL (α : Type u) [ERep α], INPUT x : Option α, ALL A,
      eCase (ALL _ : x = none, A) ⟶ₑ eCase (INPUT v, ALL _ : x = some v, A) ⟶ₑ
      splitOnE x A) := by
  eff_intro α _ x A n s
  eff_change A
  eff_cases h : x.isSome
  · eff
  · eff_apply s (x.get h) (by simp)
    eff
  · eff_apply n (by simpa using h)

@[effect] theorem can_option_rec :
    Can (ALL (α : Type u) (β : Option α → Type v) [ERep α] [∀ x, ERep (β x)],
      getE (@Option.rec α β)) := by
  eff_intro α β _ _ n s x
  eff_destruct! x with [] [v]
  · eff_change getE n; eff
  · eff_change getE (s v); eff

@[effect] theorem can_option_map :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@Option.map α β)) := by
  eff_expand Option.map
  eff

@[effect] theorem can_option_elim :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@Option.elim α β)) := by
  eff_expand Option.elim
  eff

@[effect] theorem can_option_bind :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@Option.bind α β)) := by
  eff_expand Option.bind
  eff

@[effect] theorem can_option_isNone :
    Can (ALL (α : Type u) [ERep α],
      getE (@Option.isNone α)) := by
  eff_expand Option.isNone
  eff

@[effect] theorem can_option_getD :
    Can (ALL (α : Type u) [ERep α],
      getE (@Option.getD α)) := by
  eff_expand Option.getD
  eff

@[effect] theorem can_option_any :
    Can (ALL (α : Type u) [ERep α],
      getE (@Option.any α)) := by
  eff_expand Option.any
  eff

@[effect] theorem can_option_all :
    Can (ALL (α : Type u) [ERep α],
      getE (@Option.all α)) := by
  eff_expand Option.all
  eff

@[effect] theorem can_option_guard :
    Can (ALL (α : Type u) [ERep α],
      getE (@Option.guard α)) := by
  eff_expand Option.guard
  eff

@[effect] theorem can_option_filter :
    Can (ALL (α : Type u) [ERep α],
      getE (@Option.filter α)) := by
  eff_expand Option.filter
  eff

@[effect] theorem can_option_merge :
    Can (ALL (α : Type u) [ERep α],
      getE (@Option.merge α)) := by
  eff_expand Option.merge
  eff

@[effect] theorem can_option_or :
    Can (ALL (α : Type u) [ERep α],
      getE (@Option.or α)) := by
  eff_expand Option.or
  eff

@[effect] theorem can_option_orElse :
    Can (ALL (α : Type u) [ERep α],
      getE (@Option.orElse α)) := by
  eff_expand Option.orElse
  eff

@[effect] theorem can_option_pbind :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@Option.pbind α β)) := by
  eff_expand Option.pbind
  eff

@[effect] theorem can_option_pelim :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@Option.pelim α β)) := by
  eff_expand Option.pelim
  eff

@[effect] theorem can_option_attachWith :
    Can (ALL (α : Type u) [ERep α],
      INPUT x : Option α, ALL (p : α → Prop) (h : ∀ y ∈ x, p y), getE (x.attachWith p h)) := by
  eff_expand Option.attachWith
  eff

@[effect] theorem can_option_attach :
    Can (ALL (α : Type u) [ERep α],
      getE (@Option.attach α)) := by
  eff_expand Option.attach
  eff

@[effect] theorem can_option_join :
    Can (ALL (α : Type u) [ERep α],
      getE (@Option.join α)) := by
  eff_expand Option.join
  eff

@[effect] theorem can_option_eq :
    Can (ALL (α : Type u) [ERep α],
      decEqE α ⟶ₑ decEqE (Option α)) := by
  eff_intro α _ _ x y
  eff_destruct! x with [] [v] <;> eff_destruct! y with [] [w]
  all_goals simp; eff

@[effect] theorem can_option_eq_none :
    Can (ALL (α : Type u) [ERep α],
      getE (fun x : Option α => x = none)) := by
  eff_intro α _ x
  eff_via !x.isSome = true
  · eff
  · simp

@[effect] theorem can_option_none_eq :
    Can (ALL (α : Type u) [ERep α],
      getE (fun x : Option α => none = x)) := by
  eff_intro α _ x
  rw [eq_comm]
  eff

@[effect] theorem can_option_mem :
    Can (ALL (α : Type u) [ERep α],
      decEqE α ⟶ₑ getE (fun (x : α) (o : Option α) => x ∈ o)) := by
  eff_intro α _ _ x o
  eff_change getE (o = some x)
  eff

@[effect] theorem can_option_pure :
    Can (ALL (α : Type u) [ERep α],
      getE (@Pure.pure Option _ α)) :=
  can_some

@[effect] theorem can_option_bind_notation :
    Can (ALL (α β : Type u) [ERep α] [ERep β],
      getE (@Bind.bind Option _ α β)) :=
  can_option_bind

@[effect] theorem can_option_fmap :
    Can (ALL (α β : Type u) [ERep α] [ERep β],
      getE (@Functor.map Option _ α β)) :=
  can_option_map

@[effect] theorem can_option_failure :
    Can (ALL (α : Type u) [ERep α],
      getE (@Alternative.failure Option _ α)) :=
  can_none

@[effect] theorem can_option_hOrElse :
    Can (ALL (α : Type u) [ERep α],
      getE (HOrElse.hOrElse (α := Option α) (β := Option α))) :=
  can_option_orElse

@[effect] theorem can_option_seq :
    Can (ALL (α β : Type u) [ERep α] [ERep β],
      getE (@Seq.seq Option _ α β)) := by
  eff_intro α β _ _ f x
  eff_change getE (f.bind fun g => (x ()).map g)
  eff

/-! ### Sum -/

@[effect] theorem can_sum_inl :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@Sum.inl α β)) := by
  eff_intro α β _ _ x
  eff_change getE (some x, (none : Option β))
  eff

@[effect] theorem can_sum_inr :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@Sum.inr α β)) := by
  eff_intro α β _ _ x
  eff_change getE ((none : Option α), some x)
  eff

@[effect] theorem can_sum_getLeft? :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@Sum.getLeft? α β)) := by
  eff_intro α β _ _ (s,h)
  eff_apply h eff_fst

@[effect] theorem can_sum_getRight? :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@Sum.getRight? α β)) := by
  eff_intro α β _ _ (s,h)
  eff_apply h eff_snd

@[effect] theorem splitOn_sum :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      INPUT s : α ⊕ β, ALL A,
      eCase (INPUT x, ALL _ : s = .inl x, A) ⟶ₑ
      eCase (INPUT y, ALL _ : s = .inr y, A) ⟶ₑ
      splitOnE s A) := by
  eff_intro α β _ _ s A l r
  eff_change A
  eff_destruct! h : s.getLeft? with [] [x]
  · eff_destruct! k : s.getRight? with [] [y]

    · eff_abort
      cases s <;> simp at h k
    · eff_apply r y (by cases s <;> simp_all)
      eff
  · eff_apply l x (by cases s <;> simp_all)
    eff

@[effect] theorem can_sum_rec :
    Can (ALL (α : Type u) (β : Type v) (γ : α ⊕ β → Type w)
      [ERep α] [ERep β] [∀ s, ERep (γ s)],
      getE (@Sum.rec α β γ)) := by
  eff_intro α β γ _ _ _ l r s
  eff_destruct! s with [x] [y]
  · eff_change getE (l x); eff
  · eff_change getE (r y); eff

@[effect] theorem can_sum_eq :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      decEqE α ⟶ₑ decEqE β ⟶ₑ decEqE (α ⊕ β)) := by
  eff_intro α β _ _ _ _ s t
  eff_destruct! s with [x] [y] <;> eff_destruct! t with [x'] [y']
  all_goals simp; eff

universe z

@[effect] theorem can_sum_elim :
    Can (ALL (α : Type u) (β : Type v) (γ : Type w) [ERep α] [ERep β] [ERep γ],
      getE (@Sum.elim α β γ)) := by
  eff_expand Sum.elim
  eff

@[effect] theorem can_sum_map :
    Can (ALL (α : Type u) (β : Type v) (γ : Type w) (δ : Type z) [ERep α] [ERep β] [ERep γ] [ERep δ],
      getE (@Sum.map α β γ δ)) := by
  eff_expand Sum.map
  eff

@[effect] theorem can_sum_isLeft :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@Sum.isLeft α β)) := by
  eff_expand Sum.isLeft
  eff

@[effect] theorem can_sum_isRight :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@Sum.isRight α β)) := by
  eff_expand Sum.isRight
  eff

@[effect] theorem can_sum_swap :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@Sum.swap α β)) := by
  eff_expand Sum.swap
  eff

@[effect] theorem can_sum_getLeft :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@Sum.getLeft α β)) := by
  eff_expand Sum.getLeft
  eff

@[effect] theorem can_sum_getRight :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@Sum.getRight α β)) := by
  eff_expand Sum.getRight
  eff

/-! ### More recursors -/

@[effect] theorem can_prod_rec :
    Can (ALL (α : Type u) (β : Type v) (γ : α × β → Type w)
      [ERep α] [ERep β] [∀ p, ERep (γ p)], getE (@Prod.rec α β γ)) := by
  eff_intro α β γ _ _ _ f p
  eff_destruct! p with [x y]
  eff_change getE (f x y)
  eff

@[effect] theorem can_sigma_rec :
    Can (ALL (α : Type u) (β : α → Type v) (γ : Sigma β → Type w)
      [ERep α] [∀ x, ERep (β x)] [∀ p, ERep (γ p)], getE (@Sigma.rec α β γ)) := by
  eff_intro α β γ _ _ _ f p
  eff_destruct! p with [x y]
  eff_change getE (f x y)
  eff

@[effect] theorem can_subtype_rec :
    Can (ALL (α : Type u) (p : α → Prop) (β : Subtype p → Type v)
      [ERep α] [∀ x, ERep (β x)], getE (@Subtype.rec α p β)) := by
  eff_intro α p β _ _ f x
  eff_destruct! x with [y h]
  eff_change getE (f y h)
  eff

@[effect] theorem can_bool_rec :
    Can (ALL (α : Bool → Type u) [∀ b, ERep (α b)],
      getE (@Bool.rec α)) := by
  eff_intro α _ f t b
  eff_destruct! b with [] []
  · eff_change getE f; eff
  · eff_change getE t; eff

/-! ### Natural numbers -/

@[effect] theorem eff_succ : Eff Nat.succ :=
  eff_nat_iff.mpr Computable.succ

@[effect] theorem eff_pred : Eff Nat.pred :=
  eff_nat_iff.mpr Computable.pred

@[effect] theorem eff_nat_add : Eff (fun x y : ℕ => x + y) :=
  eff_nat₂ Primrec.nat_add.to_comp

@[effect] theorem eff_nat_add_fn : Eff Nat.add := eff_nat_add

@[effect] theorem eff_nat_mul : Eff (fun x y : ℕ => x * y) :=
  eff_nat₂ Primrec.nat_mul.to_comp

@[effect] theorem eff_nat_mul_fn : Eff Nat.mul := eff_nat_mul

@[effect] theorem eff_nat_sub : Eff (fun x y : ℕ => x - y) :=
  eff_nat₂ Primrec.nat_sub.to_comp

@[effect] theorem eff_nat_sub_fn : Eff Nat.sub := eff_nat_sub

@[effect] theorem eff_nat_div : Eff (fun x y : ℕ => x / y) :=
  eff_nat₂ Primrec.nat_div.to_comp

@[effect] theorem eff_nat_div_fn : Eff Nat.div := eff_nat_div

@[effect] theorem eff_nat_mod : Eff (fun x y : ℕ => x % y) :=
  eff_nat₂ Primrec.nat_mod.to_comp

@[effect] theorem eff_nat_mod_fn : Eff Nat.mod := eff_nat_mod

@[effect] theorem eff_nat_pow : Eff (fun x y : ℕ => x ^ y) :=
  eff_nat₂ (Primrec₂.unpaired'.mp Nat.Primrec.pow).to_comp

@[effect] theorem eff_nat_pow_fn : Eff Nat.pow := eff_nat_pow

@[effect] theorem eff_nat_min : Eff (fun x y : ℕ => min x y) :=
  eff_nat₂ Primrec.nat_min.to_comp

@[effect] theorem eff_nat_min_fn : Eff Nat.min := eff_nat_min

@[effect] theorem eff_nat_max : Eff (fun x y : ℕ => max x y) :=
  eff_nat₂ Primrec.nat_max.to_comp

@[effect] theorem eff_nat_max_fn : Eff Nat.max := eff_nat_max

theorem eff_nat_eq_zero : Eff (fun n : ℕ => n = 0) := by
  eff_intro n
  rw [show getE (n = 0) = getE (1 - n) by
    by_cases h : n = 0
    · rw [getE_true h, h, Nat.sub_zero]
    · rw [getE_false h, show 1 - n = 0 by omega]]
  eff

@[effect] theorem eff_nat_le : Eff (fun x y : ℕ => x ≤ y) := by
  eff_intro x y
  rw [← Nat.sub_eq_zero_iff_le]
  eff [eff_nat_eq_zero]

@[effect] theorem eff_nat_lt : Eff (fun x y : ℕ => x < y) := by
  eff_intro x y
  eff_change getE (x+1 ≤ y)
  eff

@[effect] theorem can_nat_eq : Can (decEqE ℕ) := by
  eff_intro x y
  rw [le_antisymm_iff]
  eff

@[effect] theorem eff_nat_le_fn : Eff Nat.le := eff_nat_le

@[effect] theorem eff_nat_lt_fn : Eff Nat.lt := eff_nat_lt

@[effect] theorem eff_nat_dvd : Eff (fun x y : ℕ => x ∣ y) := by
  eff_intro x y
  rw [Nat.dvd_iff_mod_eq_zero]
  eff

@[effect] theorem eff_nat_pair : Eff Nat.pair :=
  eff_nat₂ (Computable.encode (α := ℕ × ℕ))

@[effect] theorem eff_nat_unpair : Eff Nat.unpair := by
  have a : Eff (fun n : ℕ => n.unpair.1) := eff_nat_iff.mpr (Computable.fst.comp .unpair)
  have b : Eff (fun n : ℕ => n.unpair.2) := eff_nat_iff.mpr (Computable.snd.comp .unpair)
  eff_intro n
  eff_rep
  eff

@[effect] theorem splitOn_nat :
    Can (INPUT n : ℕ, ALL A,
      eCase (ALL _ : n = 0, A) ⟶ₑ
      eCase (INPUT k : ℕ, ALL _ : n = k.succ, A) ⟶ₑ
      splitOnE n A) := by
  eff_intro n A z s
  eff_change A
  eff_cases h : n = 0
  · eff
  · eff_apply z h
  · eff_apply s (n - 1) (by omega)
    eff

theorem can_nat_induction :
    Can (ALL A : ℕ → ETask, A 0 ⟶ₑ (INPUT n, A n ⟶ₑ A (n+1)) ⟶ₑ INPUT n, A n) := by
  eff_intro A _ step
  eff_rec ih on n => n
  eff_destruct! n with [] [k]
  · eff
  · eff_apply step k
    · eff
    eff_apply ih k (by omega)
    eff

@[effect] theorem can_nat_rec :
    Can (ALL (α : ℕ → Type u) [∀ n, ERep (α n)],
      getE (@Nat.rec α)) := by
  eff_intro α _ z s
  eff_apply can_nat_induction (fun n => getE (@Nat.rec α z s n))
  · eff_change getE z
    eff
  eff_intro n _
  eff_change getE (s n (@Nat.rec α z s n))
  eff

@[effect] theorem can_iterate :
    Can (ALL (α : Type u) [ERep α], getE (@Nat.iterate α)) := by
  eff_intro α _ f
  eff_apply can_nat_induction (fun n => getE (f^[n]))
  · rw [Function.iterate_zero]
    eff
  eff_intro n _
  rw [Function.iterate_succ]
  eff

@[effect] theorem can_forall_lt :
    Can (INPUT n : ℕ, getE (fun p : (k : ℕ) → k < n → Prop => ∀ k h, p k h)) := by
  eff_rec ih on n => n
  eff_destruct! n with [] [n₀]
  · eff_intro p
    eff_true
    intro k h; omega
  eff_intro p
  let q (k : ℕ) (h : k < n₀) := p k (by omega)
  eff_have := ih n₀ (by omega) q
  · eff
  · unfold q; eff
  eff_via (∀ k h, q k h) ∧ p n₀ (by omega)
  · eff
  · apply propext
    constructor
    · rintro ⟨l,r⟩ k h
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h' | rfl
      · exact l k h'
      · exact r
    · exact fun a => ⟨fun k _ => a k _, a _ _⟩

@[effect] theorem can_forall_le :
    Can (INPUT n : ℕ, getE (fun p : (k : ℕ) → k ≤ n → Prop => ∀ k h, p k h)) := by
  eff_intro n p
  eff_via ∀ k (_ : k < n+1), p k (by omega)
  · eff
  · exact propext ⟨fun a k h => a k (by omega), fun a k _ => a k _⟩

@[effect] theorem can_exists_lt_proof :
    Can (INPUT n : ℕ, getE (fun p : (k : ℕ) → k < n → Prop => ∃ k h, p k h)) := by
  eff_intro n p
  eff_via ¬ ∀ k h, ¬ p k h
  · eff
  · simp

@[effect] theorem can_exists_le_proof :
    Can (INPUT n : ℕ, getE (fun p : (k : ℕ) → k ≤ n → Prop => ∃ k h, p k h)) := by
  eff_intro n p
  eff_via ¬ ∀ k h, ¬ p k h
  · eff
  · simp

@[effect] theorem can_exists_lt :
    Can (INPUT n : ℕ, ALL p : ℕ → Prop,
      (INPUT k, ALL _ : k < n, getE (p k)) ⟶ₑ getE (∃ k < n, p k)) := by
  eff_intro n p _
  eff_via ∃ k, ∃ _ : k < n, p k
  · eff
  · simp

@[effect] theorem can_exists_le :
    Can (INPUT n : ℕ, ALL p : ℕ → Prop,
      (INPUT k, ALL _ : k ≤ n, getE (p k)) ⟶ₑ getE (∃ k ≤ n, p k)) := by
  eff_intro n p _
  eff_via ∃ k, ∃ _ : k ≤ n, p k
  · eff
  · simp

/-- Unbounded search; only need to decide predicate values through the
least success. -/
theorem can_nat_find_partial :
    Can (ALL (p : ℕ → Prop) [DecidablePred p] (h : ∃ n, p n),
      (INPUT k, ALL _ : k ≤ Nat.find h, getE (p k)) ⟶ₑ
      getE (Nat.find h)) := by
  eff_intro p _ h dec
  eff_suffices step : INPUT k, ALL _ : k ≤ Nat.find h, getE (Nat.find h)
  · eff_apply step 0 (Nat.zero_le _)
    eff
  eff_rec ih on k hk => Nat.find h - k
  eff_cases e : p k
  · eff_apply dec k hk
    eff
  · rw [le_antisymm (Nat.find_min' h e) hk]
    eff
  · have : k ≠ Nat.find h := by rintro hf; exact e (hf.symm ▸ Nat.find_spec h)
    eff_apply ih (k+1) (by omega) (by omega)
    eff

@[effect] theorem can_nat_find :
    Can (ALL (p : ℕ → Prop) [DecidablePred p] (h : ∃ n, p n),
      getE p ⟶ₑ getE (Nat.find h)) := by
  eff_intro p _ h _
  eff_apply can_nat_find_partial p h
  eff

@[effect] theorem can_nat_findGreatest :
    Can (ALL (p : ℕ → Prop) [DecidablePred p],
      getE p ⟶ₑ getE (Nat.findGreatest p)) := by
  eff_intro p _ _
  eff_rec ih on n => n
  eff_destruct! n with [] [k]
  · rw [Nat.findGreatest]; eff
  · rw [Nat.findGreatest]
    eff_have := ih k (by omega)
    · eff
    eff

/-! ### Fin -/

@[effect] theorem can_fin_mk : Can (ALL n, getE (@Fin.mk n)) := by
  eff_intro n x _
  eff_change getE x
  eff

@[effect] theorem can_fin_val : Can (ALL n, getE (@Fin.val n)) := by
  eff_intro n x
  eff_change getE x
  eff

@[effect] theorem can_fin_zero : Can (ALL (n : ℕ) [NeZero n], getE (0 : Fin n)) := by
  eff_intro n _
  eff_rep
  rw [Fin.val_zero]
  eff

@[effect] theorem can_fin_ofNat :
    Can (INPUT n : ℕ, ALL [NeZero n], getE (Fin.ofNat n)) := by
  eff_expand Fin.ofNat
  eff

@[effect] theorem can_fin_num :
    Can (INPUT n : ℕ, ALL [NeZero n], INPUT k, getE (OfNat.ofNat k : Fin n)) := by
  eff_intro n _ k
  eff_change getE (Fin.ofNat n k)
  eff

@[effect] theorem can_fin_eq : Can (ALL n, decEqE (Fin n)) := by
  eff_intro n i j
  rw [Fin.ext_iff]
  eff

@[effect] theorem can_fin_lt : Can (ALL n, getE (fun i j : Fin n => i < j)) := by
  eff_intro n i j
  eff_change getE (i.val < j.val)
  eff

@[effect] theorem can_fin_le : Can (ALL n, getE (fun i j : Fin n => i ≤ j)) := by
  eff_intro n i j
  eff_change getE (i.val ≤ j.val)
  eff


@[effect] theorem splitOn_fin :
    Can (ALL n, INPUT i : Fin n, ALL A,
      eCase (INPUT x, ALL (h : x < n) (_ : i = ⟨x,h⟩), A) ⟶ₑ
      splitOnE i A) := by
  eff_intro n i A k
  eff_change A
  eff_apply k i.val i.isLt rfl
  eff

@[effect] theorem can_fin_rec :
    Can (ALL (n : ℕ) (β : Fin n → Type u) [∀ i, ERep (β i)],
      getE (@Fin.rec n β)) := by
  eff_intro n β _ f i
  eff_destruct! i with [x h]
  eff_change getE (f x h)
  eff

@[effect] theorem can_fin_succ : Can (ALL n, getE (@Fin.succ n)) := by
  eff_expand Fin.succ
  eff

@[effect] theorem can_fin_castLE : Can (ALL n m, getE (@Fin.castLE n m)) := by
  eff_expand Fin.castLE
  eff

@[effect] theorem can_fin_cast : Can (ALL n m, getE (@Fin.cast n m)) := by
  eff_expand Fin.cast
  eff

@[effect] theorem can_fin_castAdd : Can (ALL n m, getE (@Fin.castAdd n m)) := by
  eff_expand Fin.castAdd
  eff

@[effect] theorem can_fin_castSucc : Can (ALL n, getE (@Fin.castSucc n)) := by
  eff_expand Fin.castSucc
  eff

@[effect] theorem can_fin_addNat : Can (ALL n, getE (@Fin.addNat n)) := by
  eff_expand Fin.addNat
  eff

@[effect] theorem can_fin_natAdd : Can (ALL n, getE (@Fin.natAdd n)) := by
  eff_expand Fin.natAdd
  eff

@[effect] theorem can_fin_subNat : Can (ALL n, getE (@Fin.subNat n)) := by
  eff_expand Fin.subNat
  eff

@[effect] theorem can_fin_pred : Can (ALL n, getE (@Fin.pred n)) := by
  eff_expand Fin.pred
  eff

@[effect] theorem can_fin_castLT : Can (ALL n m, getE (@Fin.castLT n m)) := by
  eff_expand Fin.castLT
  eff

@[effect] theorem can_fin_castPred : Can (ALL n, getE (@Fin.castPred n)) := by
  eff_expand Fin.castPred
  eff

@[effect] theorem can_fin_succAbove : Can (ALL n, getE (@Fin.succAbove n)) := by
  eff_expand Fin.succAbove
  eff

@[effect] theorem can_fin_predAbove : Can (ALL n, getE (@Fin.predAbove n)) := by
  eff_expand Fin.predAbove
  eff

@[effect] theorem can_fin_rev : Can (INPUT n, getE (@Fin.rev n)) := by
  eff_expand Fin.rev
  eff

@[effect] theorem can_fin_last : Can (INPUT n, getE (@Fin.last n)) := by
  eff_expand Fin.last
  eff

@[effect] theorem can_fin_induction :
    Can (ALL (n : ℕ) (P : Fin (n+1) → Type u) [∀ i, ERep (P i)],
      getE (@Fin.induction n P)) := by
  eff_intro n P _ z s
  eff_rec ih on i => i.val
  eff_cases h : i = 0
  · eff
  · subst i
    eff_change getE z
    eff
  · eff_obtain j hj : FIND j, Fin.succ j = i
    · eff_use i.pred h
      · eff
      · simp
    subst i
    rw [Fin.induction_succ]
    eff_have := ih j.castSucc (by simp)
    · eff
    eff

@[effect] theorem can_fin_reverseInduction :
    Can (INPUT n, ALL (P : Fin (n+1) → Type u) [∀ i, ERep (P i)],
      getE (@Fin.reverseInduction n P)) := by
  eff_intro n P _ z s
  eff_rec ih on i => n - i.val
  eff_cases h : i = Fin.last n
  · eff
  · subst i
    rw [Fin.reverseInduction_last]
    eff
  · eff_obtain j hj : FIND j, Fin.castSucc j = i
    · eff_use i.castPred h
      · eff
      · simp
    subst i
    rw [Fin.reverseInduction_castSucc]
    eff_have := ih j.succ (by simp; omega)
    · eff
    eff


@[effect] theorem can_fin_cases :
    Can (ALL n, ALL (P : Fin (n+1) → Type u) [∀ i, ERep (P i)],
      getE (@Fin.cases n P)) := by
  eff_expand Fin.cases
  eff

@[effect] theorem can_fin_cons :
    Can (ALL n, ALL (P : Fin (n+1) → Type u) [∀ i, ERep (P i)],
      getE (@Fin.cons n P)) := by
  eff_expand Fin.cons
  eff

@[effect] theorem can_fin_succAboveCases :
    Can (ALL n, ALL (P : Fin (n+1) → Type u) [∀ i, ERep (P i)],
      getE (@Fin.succAboveCases n P)) := by
  eff_expand Fin.succAboveCases
  eff

@[effect] theorem can_fin_insertNth :
    Can (ALL n, ALL (P : Fin (n+1) → Type u) [∀ i, ERep (P i)],
      getE (@Fin.insertNth n P)) := by
  eff_expand Fin.insertNth
  eff

@[effect] theorem can_fin_lastCases :
    Can (INPUT n, ALL (P : Fin (n+1) → Type u) [∀ i, ERep (P i)],
      getE (@Fin.lastCases n P)) := by
  eff_expand Fin.lastCases
  eff

@[effect] theorem can_fin_tail :
    Can (ALL n, ALL (P : Fin (n+1) → Type u) [∀ i, ERep (P i)],
      getE (@Fin.tail n P)) := by
  eff_expand Fin.tail
  eff

@[effect] theorem can_fin_init :
    Can (ALL n, ALL (P : Fin (n+1) → Type u) [∀ i, ERep (P i)],
      getE (@Fin.init n P)) := by
  eff_expand Fin.init
  eff

@[effect] theorem can_fin_removeNth :
    Can (ALL n, ALL (P : Fin (n+1) → Type u) [∀ i, ERep (P i)],
      getE (@Fin.removeNth n P)) := by
  eff_expand Fin.removeNth
  eff

@[effect] theorem can_fin_snoc :
    Can (INPUT n, ALL (P : Fin (n+1) → Type u) [∀ i, ERep (P i)],
      getE (@Fin.snoc n P)) := by
  eff_intro n P _ p x i
  eff_via Fin.lastCases (motive := P) x p i
  · eff
  · cases i using Fin.lastCases <;> simp

@[effect] theorem can_fin_addCases :
    Can (INPUT m, ALL (n : ℕ) (P : Fin (m + n) → Type u) [∀ i, ERep (P i)],
      getE (@Fin.addCases m n P)) := by
  eff_expand Fin.addCases
  eff

@[effect] theorem can_fin_append :
    Can (INPUT m, ALL (n : ℕ) (α : Type u) [ERep α],
      getE (@Fin.append m n α)) := by
  eff_expand Fin.append
  eff

@[effect] theorem can_fin_add :
    Can (INPUT n, getE (fun i j : Fin n => i + j)) := by
  eff_intro n i j
  eff_change getE ((i.val + j.val) % n)
  eff

@[effect] theorem can_fin_sub :
    Can (INPUT n, getE (fun i j : Fin n => i - j)) := by
  eff_intro n i j
  eff_change getE ((n - j.val + i.val) % n)
  eff

@[effect] theorem can_fin_mul :
    Can (INPUT n, getE (fun i j : Fin n => i * j)) := by
  eff_intro n i j
  eff_change getE ((i.val * j.val) % n)
  eff

@[effect] theorem can_fin_mod :
    Can (ALL n, getE (fun i j : Fin n => i % j)) := by
  eff_intro n i j
  eff_change getE (i.val % j.val)
  eff

@[effect] theorem can_fin_div :
    Can (ALL n, getE (fun i j : Fin n => i / j)) := by
  eff_intro n i j
  eff_change getE (i.val / j.val)
  eff

@[effect] theorem can_fin_neg :
    Can (INPUT n, getE (fun i : Fin n => -i)) := by
  eff_intro n i
  eff_change getE ((n - i.val) % n)
  eff

@[effect] theorem can_fin_elim0 :
    Can (ALL (α : Type u) [ERep α], getE (@Fin.elim0 α)) := by
  eff_intro α _ i
  eff_abort
  exact Fin.elim0 i


@[effect] theorem can_forall_fin :
    Can (INPUT n, getE (fun p : Fin n → Prop => ∀ i, p i)) := by
  eff_intro n p
  eff_via ∀ x (h : x < n), p ⟨x,h⟩
  · eff
  · exact propext ⟨fun a i => a i i.isLt, fun a _ _ => a _⟩

@[effect] theorem can_exists_fin :
    Can (INPUT n, getE (fun p : Fin n → Prop => ∃ i, p i)) := by
  eff_intro n p
  eff_via ¬ ∀ i, ¬ p i
  · eff
  · simp

end OAI.NumberTheory.Transcendence.Effective
