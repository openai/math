module

public import Mathlib.SetTheory.Cardinal.Finite
public import OAI.NumberTheory.Transcendence.Eff.Search

/-!
# Effectivity with finite types

`listAll`, `finData`, finite-domain functions, equivalences; bounded
quantification and more semidecision rules.
-/

public section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

/-! ### Finite enumeration -/

theorem finite_of_listAll {α : Type u} [ERep α] (h : Can (listAll α)) : Finite α := by
  obtain ⟨_, l, hl, _⟩ := h
  exact Finite.of_surjective l.get (fun x => List.mem_iff_get.mp (hl x))

theorem can_listAll_surj :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β] (f : α → β)
      (_ : Function.Surjective f),
      listAll α ⟶ₑ getE f ⟶ₑ listAll β) := by
  eff_intro α β _ _ f surj ls _
  eff_obtain l hl := ls
  eff_use l.map f
  · eff
  · intro y
    obtain ⟨x,rfl⟩ := surj y
    exact List.mem_map.mpr ⟨x,hl x,rfl⟩

theorem can_listAll_empty_type :
    Can (ALL (α : Type u) [ERep α] [IsEmpty α], listAll α) := by
  eff_intro α _ _
  eff_use []
  · eff
  · exact isEmptyElim

@[effect] theorem can_listAll_empty : Can (listAll Empty) := by eff [can_listAll_empty_type]

@[effect] theorem can_listAll_pempty : Can (listAll PEmpty.{u+1}) := by
  eff [can_listAll_empty_type]

@[effect] theorem can_listAll_punit : Can (listAll PUnit.{u+1}) := by
  eff_use [PUnit.unit]
  · eff
  · simp


@[effect] theorem can_listAll_bool : Can (listAll Bool) := by
  eff_use [false,true]
  · eff
  · rintro (_|_) <;> simp

@[effect] theorem can_listAll_prop : Can (listAll Prop) := by
  eff_use [False,True]
  · eff
  · intro p; by_cases h : p <;> simp [h]

@[effect] theorem can_listAll_fin : Can (INPUT n, listAll (Fin n)) := by
  eff_intro n
  eff_use List.finRange n
  · eff
  · simp

@[effect] theorem can_listAll_option :
    Can (ALL (α : Type u) [ERep α], listAll α ⟶ₑ listAll (Option α)) := by
  eff_intro α _ ls
  eff_obtain l hl := ls
  eff_use none :: l.map some
  · eff
  · rintro (_|x) <;> simp [hl]

@[effect] theorem can_listAll_sum :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      listAll α ⟶ₑ listAll β ⟶ₑ listAll (α ⊕ β)) := by
  eff_intro α β _ _ ls ms
  eff_obtain l hl := ls
  eff_obtain m hm := ms
  eff_use l.map Sum.inl ++ m.map Sum.inr
  · eff
  · rintro (x|y) <;> simp [hl,hm]

@[effect] theorem can_listAll_prod :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      listAll α ⟶ₑ listAll β ⟶ₑ listAll (α × β)) := by
  eff_intro α β _ _ ls ms
  eff_obtain l hl := ls
  eff_obtain m hm := ms
  eff_use l.product m
  · eff
  · rintro ⟨x,y⟩; simp [hl,hm]


@[effect] theorem can_listAll_ulift :
    Can (ALL (α : Type u) [ERep α], listAll α ⟶ₑ listAll (ULift.{v} α)) := by
  eff_intro α _ _
  eff_apply can_listAll_surj α (ULift.{v} α) ULift.up (fun z => ⟨z.down,rfl⟩) <;> eff

@[effect] theorem can_listAll_subtype :
    Can (ALL (α : Type u) [ERep α] (p : α → Prop),
      listAll α ⟶ₑ getE p ⟶ₑ listAll (Subtype p)) := by
  classical
  eff_intro α _ p ls _
  eff_obtain l hl := ls
  eff_use l.filterMap fun x => if h : p x then some ⟨x,h⟩ else none
  · eff
  · intro z
    exact List.mem_filterMap.mpr ⟨z.val, hl _, by simp [z.property]⟩

@[effect] theorem can_listAll_sigma :
    Can (ALL (α : Type u) (β : α → Type v) [ERep α] [∀ x, ERep (β x)],
      listAll α ⟶ₑ (INPUT x, listAll (β x)) ⟶ₑ listAll (Sigma β)) := by
  eff_intro α β _ _ ls ms
  eff_obtain l hl := ls
  eff_obtain xss hss := can_list_choose α (List (Sigma β))
    (fun x ys => ∀ y : β x, Sigma.mk x y ∈ ys) l
  · eff
  · eff_intro x _
    eff_obtain m hm := ms x
    · eff
    eff_use m.map fun y => ⟨x,y⟩
    · eff
    · exact fun y => List.mem_map.mpr ⟨y,hm y,rfl⟩

  eff_use xss.flatten
  · eff
  · rintro ⟨x,y⟩
    obtain ⟨ys,hys,h⟩ := (match_of_forall₂ hss).1 x (hl x)
    exact List.mem_flatten.mpr ⟨ys,hys,h y⟩

/-! ### Quantification -/

@[effect 500] theorem can_forall_finite :
    Can (ALL (α : Type u) [ERep α], listAll α ⟶ₑ
      getE (fun p : α → Prop => ∀ x, p x)) := by
  eff_intro α _ ls p
  eff_obtain l hl := ls
  eff_via ∀ x ∈ l, p x
  · eff
  · simp [hl]

@[effect 500] theorem can_exists_finite :
    Can (ALL (α : Type u) [ERep α], listAll α ⟶ₑ
      getE (fun p : α → Prop => ∃ x, p x)) := by
  eff_intro α _ _ p
  eff_via ¬ ∀ x, ¬ p x
  · eff
  · simp

@[effect] theorem can_nonempty_finite :
    Can (ALL (α : Type u) [ERep α], listAll α ⟶ₑ getE (Nonempty α)) := by
  eff_intro α _ _
  eff_via ∃ _ : α, True
  · eff
  · simp

@[effect] theorem can_semi_list_forall :
    Can (ALL (α : Type u) [ERep α], INPUT l : List α,
      ALL p : ∀ x, x ∈ l → Prop,
      (INPUT x, ALL h : x ∈ l, semi (p x h)) ⟶ₑ
      semi (∀ x h, p x h)) := by
  eff_intro α _
  eff_list_induction y ys ih
  · eff_intro p _
    eff_true_semi
    simp
  eff_intro p g
  eff_semi_via p y (by simp) ∧ ∀ x (hx : x ∈ ys), p x (by simp [hx])
  · eff_apply can_semi_and
    · eff_apply g y (by simp)
      eff
    · eff_intro _
      eff_apply ih
      eff_intro x hx
      eff_apply g x (by simp [hx])
      eff
  · exact ⟨fun ⟨a,b⟩ x h => by
      rcases List.mem_cons.mp h with rfl | h'
      · exact a
      · exact b x h',
      fun h => ⟨h _ _, fun _ _ => h _ _⟩⟩

@[effect] theorem can_semi_list_exists_proof :
    Can (ALL (α : Type u) [ERep α], INPUT l : List α,
      ALL p : ∀ x, x ∈ l → Prop,
      (INPUT x, ALL h : x ∈ l, semi (p x h)) ⟶ₑ
      semi (∃ x h, p x h)) := by
  eff_intro α _ l p g
  eff_semi_via ∃ i, p (l.get i) (List.get_mem _ _)
  · eff_apply can_semi_exists
    · eff
    · eff_intro i
      eff_apply g (l.get i) (List.get_mem _ _)
      eff
  · constructor
    · rintro ⟨i,h⟩
      exact ⟨_,_,h⟩
    · rintro ⟨x,hx,h⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
      exact ⟨i,h⟩

@[effect] theorem can_semi_list_exists :
    Can (ALL (α : Type u) [ERep α], INPUT l : List α,
      ALL p : α → Prop,
      (INPUT x, ALL _ : x ∈ l, semi (p x)) ⟶ₑ
      semi (∃ x ∈ l, p x)) := by
  eff_intro α _ l p _
  eff_semi_via ∃ x, ∃ _ : x ∈ l, p x
  · eff
  · simp

@[effect 500] theorem can_semi_forall_finite :
    Can (ALL (α : Type u) [ERep α] (p : α → Prop),
      listAll α ⟶ₑ (INPUT x, semi (p x)) ⟶ₑ semi (∀ x, p x)) := by
  eff_intro α _ p ls _
  eff_obtain l hl := ls
  eff_semi_via ∀ x ∈ l, p x
  · eff
  · simp [hl]


@[effect] theorem can_semi_forall_lt :
    Can (INPUT n : ℕ, ALL p : ∀ k, k < n → Prop,
      (INPUT k, ALL h : k < n, semi (p k h)) ⟶ₑ semi (∀ k h, p k h)) := by
  eff_intro n p g
  eff_semi_via ∀ i : Fin n, p i i.isLt
  · eff_apply can_semi_forall_finite
    · eff
    · eff_intro i
      eff_apply g i.val i.isLt
      eff
  · exact ⟨fun t k h => t ⟨k,h⟩, fun t i => t i _⟩

@[effect] theorem can_semi_forall_le :
    Can (INPUT n : ℕ, ALL p : ∀ k, k ≤ n → Prop,
      (INPUT k, ALL h : k ≤ n, semi (p k h)) ⟶ₑ semi (∀ k h, p k h)) := by
  eff_intro n p g
  eff_semi_via ∀ k (_ : k < n+1), p k (by omega)
  · eff_apply can_semi_forall_lt
    · eff
    · eff_intro k hk
      eff_apply g k (by omega)
      eff
  · exact ⟨fun t k h => t k (by omega), fun t k _ => t k _⟩

/-! ### Semideciding equality -/

@[effect] theorem can_semi_eq_prod :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      semiEqE α ⟶ₑ semiEqE β ⟶ₑ semiEqE (α × β)) := by
  eff_intro α β _ _ _ _ x y
  rw [Prod.ext_iff]
  eff

@[effect] theorem can_semi_eq_subtype :
    Can (ALL (α : Type u) [ERep α] (p : α → Prop),
      semiEqE α ⟶ₑ semiEqE (Subtype p)) := by
  eff_intro α _ p _ x y
  rw [Subtype.ext_iff]
  eff

@[effect] theorem can_semi_eq_ulift :
    Can (ALL (α : Type u) [ERep α],
      semiEqE α ⟶ₑ semiEqE (ULift.{v} α)) := by
  eff_intro α _ _ x y
  rw [ULift.ext_iff]
  eff

@[effect] theorem can_semi_eq_option :
    Can (ALL (α : Type u) [ERep α], semiEqE α ⟶ₑ semiEqE (Option α)) := by
  eff_intro α _ _ x y
  eff_destruct! x with [] [v] <;> eff_destruct! y with [] [w]
  all_goals simp; eff

@[effect] theorem can_semi_eq_sum :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      semiEqE α ⟶ₑ semiEqE β ⟶ₑ semiEqE (α ⊕ β)) := by
  eff_intro α β _ _ _ _ x y
  eff_destruct! x with [v] [v] <;> eff_destruct! y with [w] [w]
  all_goals simp; eff

@[effect] theorem can_semi_eq_list :
    Can (ALL (α : Type u) [ERep α], semiEqE α ⟶ₑ semiEqE (List α)) := by
  eff_intro α _ _ x y
  rw [List.ext_get_iff]
  eff


@[effect] theorem can_semi_eq_sigma :
    Can (ALL (α : Type u) (β : α → Type v) [ERep α] [∀ x, ERep (β x)],
      semiEqE α ⟶ₑ (INPUT x, semiEqE (β x)) ⟶ₑ semiEqE (Sigma β)) := by
  eff_intro α β _ _ _ _ p q
  eff_destruct! p with [x y]
  eff_destruct! q with [x' y']
  rw [Sigma.mk.inj_iff]
  eff_apply can_semi_and
  · eff
  eff_intro h
  subst x'
  simp only [heq_eq_eq]
  eff

@[effect] theorem can_eq_pi :
    Can (ALL (α : Type u) (β : α → Type v) [ERep α] [∀ x, ERep (β x)],
      listAll α ⟶ₑ (INPUT x, decEqE (β x)) ⟶ₑ decEqE ((x : α) → β x)) := by
  eff_intro α β _ _ _ _ f g
  rw [funext_iff]
  eff

@[effect] theorem can_semi_eq_pi :
    Can (ALL (α : Type u) (β : α → Type v) [ERep α] [∀ x, ERep (β x)],
      listAll α ⟶ₑ (INPUT x, semiEqE (β x)) ⟶ₑ semiEqE ((x : α) → β x)) := by
  eff_intro α β _ _ _ _ f g
  rw [funext_iff]
  eff

@[effect] theorem can_semi_list_mem :
    Can (ALL (α : Type u) [ERep α],
      semiEqE α ⟶ₑ getE (fun (x : α) (l : List α) => semi (x ∈ l))) := by
  eff_intro α _ _ x l
  rw [List.mem_iff_get]
  eff

/-! ### Equivalences -/

noncomputable instance repEquiv {α : Type u} {β : Type v} [ERep α] [ERep β] :
    ERep (α ≃ β) :=
  .via fun e => (e.toFun, e.invFun)

@[effect] theorem can_equiv_mk :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@Equiv.mk α β)) := by
  eff_intro α β _ _ f g _ _
  eff_change getE f ∧ₑ getE g
  eff

@[effect] theorem can_equiv_toFun :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@Equiv.toFun α β)) := by
  eff_intro α β _ _ (e,h)
  eff_apply h eff_fst

@[effect] theorem can_equiv_invFun :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@Equiv.invFun α β)) := by
  eff_intro α β _ _ (e,h)
  eff_apply h eff_snd

@[effect] theorem can_equiv_coe :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (fun e : α ≃ β => (e : α → β))) :=
  can_equiv_toFun


universe z

@[effect] theorem can_equiv_refl :
    Can (ALL (α : Type u) [ERep α],
      getE (@Equiv.refl α)) := by
  eff_expand Equiv.refl
  eff

@[effect] theorem can_equiv_symm :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@Equiv.symm α β)) := by
  eff_expand Equiv.symm
  eff

@[effect] theorem can_equiv_trans :
    Can (ALL (α : Type u) (β : Type v) (γ : Type w) [ERep α] [ERep β] [ERep γ],
      getE (@Equiv.trans α β γ)) := by
  eff_expand Equiv.trans
  eff

@[effect] theorem can_equiv_prodComm :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@Equiv.prodComm α β)) := by
  eff_expand Equiv.prodComm
  eff

@[effect] theorem can_equiv_prodCongr :
    Can (ALL (α : Type u) (β : Type v) (γ : Type w) (δ : Type z) [ERep α] [ERep β] [ERep γ] [ERep δ],
      getE (@Equiv.prodCongr α β γ δ)) := by
  eff_expand Equiv.prodCongr
  eff

@[effect] theorem can_equiv_sumCongr :
    Can (ALL (α : Type u) (β : Type v) (γ : Type w) (δ : Type z) [ERep α] [ERep β] [ERep γ] [ERep δ],
      getE (@Equiv.sumCongr α β γ δ)) := by
  eff_expand Equiv.sumCongr
  eff

@[effect] theorem can_equiv_arrowCongr :
    Can (ALL (α : Type u) (β : Type v) (γ : Type w) (δ : Type z) [ERep α] [ERep β] [ERep γ] [ERep δ],
      getE (@Equiv.arrowCongr α β γ δ)) := by
  eff_expand Equiv.arrowCongr
  eff

@[effect] theorem can_equiv_piCongrLeft' :
    Can (ALL (α : Type u) (β : Type v) (P : α → Type w)
      [ERep α] [ERep β] [∀ a, ERep (P a)],
      getE (@Equiv.piCongrLeft' α β P)) := by
  eff_expand Equiv.piCongrLeft'
  eff

@[effect] theorem can_equiv_piCongrLeft :
    Can (ALL (α : Type u) (β : Type v) (P : β → Type w)
      [ERep α] [ERep β] [∀ b, ERep (P b)],
      getE (@Equiv.piCongrLeft α β P)) := by
  eff_expand Equiv.piCongrLeft
  eff (full)

@[effect] theorem can_pi_map :
    Can (ALL (α : Type u) (P : α → Type v) (Q : α → Type w)
      [ERep α] [∀ a, ERep (P a)] [∀ a, ERep (Q a)],
      getE (@Pi.map α P Q)) := by
  eff_expand Pi.map
  eff

@[effect] theorem can_equiv_piCongrRight :
    Can (ALL (α : Type u) (P : α → Type v) (Q : α → Type w)
      [ERep α] [∀ a, ERep (P a)] [∀ a, ERep (Q a)],
      getE (@Equiv.piCongrRight α P Q)) := by
  eff_expand Equiv.piCongrRight
  eff

/-- Effective bijection gives effective equivalence if domain is
enumerable and codomain has semi-decidable equality. -/
theorem can_equiv_of_coe :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β] (e : α ≃ β),
      enumerate α ⟶ₑ semiEqE β ⟶ₑ getE (e : α → β) ⟶ₑ getE e) := by
  eff_intro α β _ _ e _ _ _
  eff_change getE (e : α → β) ∧ₑ getE (e.symm : β → α)
  eff_split
  · eff

  eff_intro y
  eff_search_eq fun x => e x = y
  · exact fun x => e.eq_symm_apply.symm
  · eff
  · eff

@[effect] theorem can_equiv_ofBijective :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β]
      (f : α → β) (h : Function.Bijective f),
      enumerate α ⟶ₑ semiEqE β ⟶ₑ getE f ⟶ₑ getE (Equiv.ofBijective f h)) := by
  eff_intro α β _ _ f h _ _ _
  eff_apply can_equiv_of_coe
  · eff
  · eff
  · eff_change getE f
    eff

theorem can_finData_transfer :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      INPUT _ : α ≃ β, finData α ⟶ₑ finData β) := by
  eff_intro α β _ _ e _
  eff_split
  · eff_intro x y
    rw [← e.symm.injective.eq_iff]
    eff
  · eff_apply can_listAll_surj α β (e : α → β) e.surjective <;> eff

/-! ### Equivalence with Fin -/

theorem can_listAll_nodup :
    Can (ALL (α : Type u) [ERep α], finData α ⟶ₑ
      FIND l : List α, (∀ x, x ∈ l) ∧ l.Nodup) := by
  classical
  eff_intro α _ d
  eff_obtain l hl := d eff_snd
  eff_use l.dedup
  · eff
  · exact ⟨fun x => List.mem_dedup.mpr (hl x), List.nodup_dedup _⟩

theorem can_equiv_fin :
    Can (ALL (α : Type u) [ERep α], finData α ⟶ₑ
      SOME (n : ℕ) (e : Fin n ≃ α), getE n ∧ₑ getE e) := by
  eff_intro α _ _
  eff_obtain l hl := can_listAll_nodup α
  · eff
  eff_use l.length
  eff_use Equiv.ofBijective l.get ⟨List.nodup_iff_injective_get.mp hl.2,
    fun x => List.mem_iff_get.mp (hl.1 x)⟩
  eff_split
  · eff
  · eff_apply can_equiv_ofBijective <;> eff

@[effect] theorem can_card :
    Can (ALL (α : Type u) [ERep α], finData α ⟶ₑ getE (Nat.card α)) := by
  eff_intro α _ _
  eff_obtain n e := can_equiv_fin α
  · eff
  rw [Nat.card_eq_of_equiv_fin e.symm]
  eff

@[effect] theorem can_fintype_card :
    Can (ALL (α : Type u) [ERep α] [Fintype α],
      finData α ⟶ₑ getE (Fintype.card α)) := by
  eff_intro α _ _ _
  rw [← Nat.card_eq_fintype_card]
  eff


@[effect] theorem can_finCongr : Can (ALL n m, getE (@finCongr n m)) := by
  eff_expand finCongr
  eff

theorem can_equiv_fin_card :
    Can (ALL (α : Type u) [ERep α], finData α ⟶ₑ
      SOME e : Fin (Nat.card α) ≃ α, getE e) := by
  eff_intro α _ _
  eff_obtain n e := can_equiv_fin α
  · eff
  rw [Nat.card_eq_of_equiv_fin e.symm]
  eff_use e
  eff

/-! ### Functions on a finite domain -/

@[effect 500] theorem can_enum_pi :
    Can (ALL (α : Type u) (β : α → Type v)
      [ERep α] [∀ a, ERep (β a)],
      finData α ⟶ₑ (INPUT a, enumerate (β a)) ⟶ₑ
      enumerate ((a : α) → β a)) := by
  eff_intro α β _ _ _ alg
  eff_obtain n e := can_equiv_fin α
  · eff
  eff_apply can_enum_surj _ _ (Equiv.piCongrLeft β e) (Equiv.piCongrLeft β e).surjective
  · eff
  · eff

theorem can_listAll_fin_pi :
    Can (INPUT n, ALL (β : Fin n → Type u) [∀ i, ERep (β i)],
      (INPUT i, listAll (β i)) ⟶ₑ listAll ((i : Fin n) → β i)) := by
  eff_apply can_nat_induction
  · eff_intro β _ _
    eff_use [fun i => i.elim0]
    · eff
    · intro f
      exact List.mem_singleton.mpr (funext fun i => i.elim0)
  eff_intro n ih β _ _
  eff_have := ih (fun i => β i.succ)
  · eff
  eff_apply can_listAll_surj (β 0 × ((i : Fin n) → β i.succ)) ((i : Fin (n+1)) → β i)
    (fun z => Fin.cons z.1 z.2)
    (fun f => ⟨(f 0, Fin.tail f), Fin.cons_self_tail f⟩)
  · eff
  eff

@[effect] theorem can_listAll_pi :
    Can (ALL (α : Type u) (β : α → Type v)
      [ERep α] [∀ a, ERep (β a)],
      finData α ⟶ₑ (INPUT a, listAll (β a)) ⟶ₑ
      listAll ((a : α) → β a)) := by
  eff_intro α β _ _ _ _
  eff_obtain n e := can_equiv_fin α
  · eff
  eff_apply can_listAll_surj _ _ (Equiv.piCongrLeft β e)
    (Equiv.piCongrLeft β e).surjective
  · eff_apply can_listAll_fin_pi
    · eff
    · eff
  eff

@[effect] theorem can_LeftInverse :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      finData α ⟶ₑ getE (@Function.LeftInverse α β)) := by
  unfold Function.LeftInverse
  eff

@[effect] theorem can_RightInverse :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      finData β ⟶ₑ getE (@Function.RightInverse α β)) := by
  unfold Function.RightInverse
  eff

@[effect] theorem can_Injective :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      finData α ⟶ₑ decEqE β ⟶ₑ getE (@Function.Injective α β)) := by
  unfold Function.Injective
  eff

@[effect] theorem can_Surjective :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      listAll α ⟶ₑ finData β ⟶ₑ getE (@Function.Surjective α β)) := by
  unfold Function.Surjective
  eff

@[effect] theorem can_Bijective :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      finData α ⟶ₑ finData β ⟶ₑ getE (@Function.Bijective α β)) := by
  unfold Function.Bijective
  eff

@[effect] theorem can_dec_eq_equiv :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      listAll α ⟶ₑ decEqE β ⟶ₑ decEqE (α ≃ β)) := by
  eff_intro α β _ _ _ _ x y
  rw [Equiv.ext_iff]
  eff

@[effect] theorem can_semi_eq_equiv :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      listAll α ⟶ₑ semiEqE β ⟶ₑ semiEqE (α ≃ β)) := by
  eff_intro α β _ _ _ _ x y
  rw [Equiv.ext_iff]
  eff


@[effect] theorem can_listAll_equiv :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      finData α ⟶ₑ finData β ⟶ₑ listAll (α ≃ β)) := by
  eff_intro α β _ _ _ _
  eff_apply can_listAll_surj {f : α → β // Function.Bijective f} (α ≃ β)
    (fun f => Equiv.ofBijective f.val f.property)
  · intro e
    exact ⟨⟨e,e.bijective⟩, Equiv.ext fun _ => rfl⟩
  · eff
  eff

@[effect] theorem can_perm_mul :
    Can (ALL (α : Type u) [ERep α],
      getE (fun x y : Equiv.Perm α => x * y)) := by
  eff_intro α _ x y
  eff_change getE (y.trans x)
  eff

@[effect] theorem can_perm_one :
    Can (ALL (α : Type u) [ERep α], getE (1 : Equiv.Perm α)) := by
  eff_intro α _
  eff_change getE (Equiv.refl α)
  eff

@[effect] theorem can_perm_inv :
    Can (ALL (α : Type u) [ERep α], getE (fun x : Equiv.Perm α => x⁻¹)) := by
  eff_intro α _ x
  eff_change getE x.symm
  eff

/-! ### Examples -/

example : Can (INPUT n, finData ((Fin n → Prop) ≃ (Option (Fin n) → Bool))) := by eff

example : Can (INPUT n, enumerate (List (Fin n → Fin (n+1) → ℕ))) := by eff

example :
    Can (ALL (α : Type u) [ERep α], semiEqE α ⟶ₑ
      INPUT n, semiEqE (List (Fin n → α))) := by eff

example : Eff (fun (n : ℕ) (p : Fin n → Prop) =>
    ∀ f : Fin n → Fin n, ∃ i : Fin n, p (f i)) := by eff

example : Eff (fun (p : ℕ → Prop) (q : List ℕ) =>
    semi (∃ n : ℕ, ∀ x ∈ q, ∃ k, p (x+n+k))) := by eff

end OAI.NumberTheory.Transcendence.Effective
