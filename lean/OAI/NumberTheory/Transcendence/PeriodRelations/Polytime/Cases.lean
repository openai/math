module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Unary

/-!
# Option, Sum, short tupling

Partly adapted from OAI.NumberTheory.Transcendence.Eff.DataOps.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Polytime

universe u v w z
variable {s : Shape}

@[pt_rule] theorem can_none :
    CanPT (ALLP (α : Type u) [PRep α], Get (none : Option α)) := by
  pt_intro α _
  pt_change Get PWord.nil
  pt

@[pt_rule] theorem can_some :
    CanPT (ALLP (α : Type u) [PRep α], ApplyP (@some α)) := by
  pt_intro α _ x
  pt_change Get PWord.nil ⋏ₚ Get x
  pt

@[pt_rule] theorem can_option_eq_none :
    CanPT (ALLP (α : Type u) [PRep α],
      INPUTP x : Option α, Get (x = none)) := by
  pt_intro α _ x
  pt_obtain w hw := asWord (Get x)
  · pt
  pt_via (w = .nil)
  · pt
  · cases x with
    | none => simp [show w = _ from hw]
    | some x => obtain ⟨_,_,_,_,rfl⟩ := hw; simp

@[pt_rule] theorem can_option_none_eq :
    CanPT (ALLP (α : Type u) [PRep α],
      INPUTP x : Option α, Get (none = x)) := by
  pt_intro α _ x
  rw [eq_comm]
  pt

@[pt_rule] theorem splitOn_option :
    CanPT (ALLP (α : Type u) [PRep α],
      INPUTP x : Option α, ALLP A : PTask s,
      eCase (ALLP _ : x = none, A) ⟶ₚ
      eCase (INPUTP a, ALLP _ : x = some a, A) ⟶ₚ
      splitOnE x A) := by
  pt_intro α _ (x,hx) A n k
  pt_change A
  pt_cases h : x = none
  · pt
  · pt_apply n h pt_stop
  · obtain ⟨a,rfl⟩ := Option.ne_none_iff_exists'.mp h
    pt_apply k a rfl pt_stop
    pt_apply hx pt_snd

@[pt_rule] theorem can_option_eq :
    CanPT (ALLP (α : Type u) [PRep α], EqP α ⟶ₚ EqP (Option α)) := by
  pt_intro α _ _ x y
  pt_destruct! x with [] [a]
  · pt
  pt_destruct! y with [] [b]
  · pt
  rw [Option.some.injEq]
  pt

@[pt_rule] theorem can_option_isSome :
    CanPT (ALLP (α : Type u) [PRep α], ApplyP (@Option.isSome α)) := by
  pt_intro α _ x
  pt_destruct! x with [] [a] <;> simp <;> pt

@[pt_rule] theorem can_option_isNone :
    CanPT (ALLP (α : Type u) [PRep α], ApplyP (@Option.isNone α)) := by
  pt_intro α _ x
  pt_destruct! x with [] [a] <;> simp <;> pt

@[pt_rule] theorem can_option_getD :
    CanPT (ALLP (α : Type u) [PRep α], ApplyP₂ (@Option.getD α)) := by
  pt_intro α _ x d
  pt_destruct! x with [] [a] <;> simp <;> pt

@[pt_rule] theorem can_option_get :
    CanPT (ALLP (α : Type u) [PRep α], ApplyP₂ (@Option.get α)) := by
  pt_intro α _ x h
  pt_destruct! x with [] [a]
  · pt_abort
    simp at h
  · simp; pt

@[pt_rule] theorem can_option_map :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β],
      INPUTP x : Option α, ALLP f : α → β,
        (INPUTP a, ALLP _ : x = some a, Get (f a)) ⟶ₚ Get (x.map f)) := by
  pt_intro α β _ _ x f _
  pt_destruct! x with [] [a] <;> simp <;> pt

@[pt_rule] theorem can_option_bind :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β],
      INPUTP x : Option α, ALLP f : α → Option β,
        (INPUTP a, ALLP _ : x = some a, Get (f a)) ⟶ₚ Get (x.bind f)) := by
  pt_intro α β _ _ x f _
  pt_destruct! x with [] [a] <;> simp <;> pt

@[pt_rule] theorem can_option_bindNot :
    CanPT (ALLP (α : Type u) (β : Type u) [PRep α] [PRep β],
      INPUTP x : Option α, ALLP f : α → Option β,
        (INPUTP a, ALLP _ : x = some a, Get (f a)) ⟶ₚ Get (x >>= f)) := by
  pt_intro α β _ _ x f _
  pt_destruct! x with [] [a] <;> simp <;> pt

@[pt_rule] theorem can_option_elim :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β],
      INPUTP x : Option α, ALLP (b : β) (f : α → β),
        (ALLP _ : x = none, Get b) ⟶ₚ
        (INPUTP a, ALLP _ : x = some a, Get (f a)) ⟶ₚ Get (x.elim b f)) := by
  pt_intro α β _ _ x b f _ _
  pt_destruct! x with [] [a] <;> simp <;> pt

@[pt_rule] theorem can_inl :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β], ApplyP (@Sum.inl α β)) := by
  pt_intro α β _ _ a
  pt_change Get false ⋏ₚ Get a
  pt

@[pt_rule] theorem can_inr :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β], ApplyP (@Sum.inr α β)) := by
  pt_intro α β _ _ b
  pt_change Get true ⋏ₚ Get b
  pt

@[pt_rule] theorem can_isRight :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β], ApplyP (@Sum.isRight α β)) := by
  pt_intro α β _ _ x
  pt_obtain w hw := asWord (Get x)
  · pt
  pt_apply ofWord (Get x.isRight) w.left (by
    cases x <;> obtain ⟨_,_,ha,_,rfl⟩ := hw <;> exact ha)
  pt

@[pt_rule] theorem splitOn_sum :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β],
      INPUTP x : α ⊕ β, ALLP A : PTask s,
        eCase (INPUTP a, ALLP _ : x = .inl a, A) ⟶ₚ
        eCase (INPUTP b, ALLP _ : x = .inr b, A) ⟶ₚ
        splitOnE x A) := by
  pt_intro α β _ _ (x,hx) A l r
  pt_change A
  pt_cases h : x.isRight
  · pt
  · obtain ⟨b,rfl⟩ : ∃ b, x = .inr b := by cases x <;> simp_all
    pt_apply r b rfl pt_stop
    pt_apply hx pt_snd
  · obtain ⟨a,rfl⟩ : ∃ a, x = .inl a := by cases x <;> simp_all
    pt_apply l a rfl pt_stop
    pt_apply hx pt_snd

@[pt_rule] theorem can_sum_eq :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β],
      EqP α ⟶ₚ EqP β ⟶ₚ EqP (α ⊕ β)) := by
  pt_intro α β _ _ _ _ x y
  pt_destruct! x with [a] [b] <;> pt_destruct! y with [a'] [b'] <;> simp <;> pt

@[pt_rule] theorem can_sum_isLeft :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β],
      ApplyP (@Sum.isLeft α β)) := by
  pt_intro α β _ _ x
  pt_destruct! x with [a] [b] <;> simp <;> pt

@[pt_rule] theorem can_sum_getLeft? :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β],
      ApplyP (@Sum.getLeft? α β)) := by
  pt_intro α β _ _ x
  pt_destruct! x with [a] [b] <;> simp <;> pt

@[pt_rule] theorem can_sum_getRight? :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β],
      ApplyP (@Sum.getRight? α β)) := by
  pt_intro α β _ _ x
  pt_destruct! x with [a] [b] <;> simp <;> pt

@[pt_rule] theorem can_sum_swap :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β],
      ApplyP (@Sum.swap α β)) := by
  pt_intro α β _ _ x
  pt_destruct! x with [a] [b] <;> simp <;> pt

@[pt_rule] theorem can_sum_getLeft :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β],
      ApplyP₂ (@Sum.getLeft α β)) := by
  pt_intro α β _ _ x h
  pt_destruct! x with [a] [b]
  · pt_change Get a; pt
  · pt_abort; simp at h

@[pt_rule] theorem can_sum_getRight :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β],
      ApplyP₂ (@Sum.getRight α β)) := by
  pt_intro α β _ _ x h
  pt_destruct! x with [a] [b]
  · pt_abort; simp at h
  · pt_change Get b; pt

@[pt_rule] theorem can_sum_elim :
    CanPT (ALLP (α : Type u) (β : Type v) (γ : Type w) [PRep α] [PRep β] [PRep γ],
      INPUTP x : α ⊕ β, ALLP (f : α → γ) (g : β → γ),
        (INPUTP a, ALLP _ : x = .inl a, Get (f a)) ⟶ₚ
        (INPUTP b, ALLP _ : x = .inr b, Get (g b)) ⟶ₚ
        Get (Sum.elim f g x)) := by
  pt_intro α β γ _ _ _ x f g _ _
  pt_destruct! x with [a] [b] <;> simp <;> pt

@[pt_rule] theorem short_prod_mk :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β] (a : α) (b : β),
      ShortP a ⟶ₚ ShortP b ⟶ₚ ShortP (a,b)) := by
  pt_intro α β _ _ a b _ _
  pt_change ShortTask (Get a ⋏ₚ Get b)
  pt

@[pt_rule] theorem short_prod :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β] (x : α × β),
      ShortP x.1 ⟶ₚ ShortP x.2 ⟶ₚ ShortP x) := by
  pt_intro α β _ _ x
  pt_apply short_prod_mk α β x.1 x.2 pt_stop

@[pt_rule] theorem short_sigma_mk :
    CanPT (ALLP (α : Type u) (β : α → Type v) [PRep α] [∀ x, PRep (β x)] (a : α) (b : β a),
      ShortP a ⟶ₚ ShortP b ⟶ₚ ShortP (⟨a,b⟩ : Sigma β)) := by
  pt_intro α β _ _ a b _ _
  pt_change ShortTask (Get a ⋏ₚ Get b)
  pt

@[pt_rule] theorem short_sigma :
    CanPT (ALLP (α : Type u) (β : α → Type v) [PRep α] [∀ x, PRep (β x)] (x : Sigma β),
      ShortP x.1 ⟶ₚ ShortP x.2 ⟶ₚ ShortP x) := by
  pt_intro α β _ _ x
  pt_apply short_sigma_mk α β x.1 x.2 pt_stop

@[pt_rule] theorem short_subtype :
    CanPT (ALLP (α : Type u) [PRep α] (p : α → Prop) (x : Subtype p),
      ShortP x.val ⟶ₚ ShortP x) := by
  pt_intro α _ p x _
  pt_change ShortP x.val
  pt

@[pt_rule] theorem short_subtype_mk :
    CanPT (ALLP (α : Type u) [PRep α] (p : α → Prop) (a : α) (h : p a),
      ShortP a ⟶ₚ ShortP (⟨a,h⟩ : Subtype p)) := by
  pt_intro α _ p a h _
  pt_change ShortP a
  pt

@[pt_rule] theorem short_ulift :
    CanPT (ALLP (α : Type u) [PRep α] (x : ULift.{v} α),
      ShortP x.down ⟶ₚ ShortP x) := by
  pt_intro α _ x _
  pt_change ShortP x.down
  pt

@[pt_rule] theorem short_unit :
    CanPT (ALLP x : PUnit.{u+1}, ShortP x) := by
  pt_intro x
  pt_change ShortP PWord.nil
  pt

@[pt_rule] theorem short_none :
    CanPT (ALLP (α : Type u) [PRep α], ShortP (none : Option α)) := by
  pt_intro α _
  pt_change ShortP PWord.nil
  pt

@[pt_rule] theorem short_some_op :
    CanPT (ALLP (α : Type u) [PRep α] (x : α),
      ShortP x ⟶ₚ ShortP (some x)) := by
  pt_intro α _ x _
  pt_change ShortTask (Get PWord.nil ⋏ₚ Get x)
  pt

/-- Ghost case split for bounds (no need to decide the condition). -/
theorem little_split :
    CanPT (ALLP (p : Prop) (n : ℕ),
      (ALLP _ : p, Little n) ⟶ₚ (ALLP _ : ¬p, Little n) ⟶ₚ Little n) := by
  classical
  pt_intro p n l r
  pt_obtain a ha := boundPT p (fun _ => n)
  · pt_apply l pt_stop
  pt_obtain b hb := boundPT (¬p) (fun _ => n)
  · pt_apply r pt_stop
  pt_use max a b
  · pt
  · exact if h : p then le_max_of_le_left (ha h) else le_max_of_le_right (hb h)

theorem short_split :
    CanPT (ALLP (p : Prop) (α : Sort u) [PRep α] (x : α),
      (ALLP _ : p, ShortP x) ⟶ₚ (ALLP _ : ¬p, ShortP x) ⟶ₚ ShortP x) := by
  pt_intro p α _ x l r w h
  pt_apply little_split p
  · pt_intro g
    pt_apply l g w h
  · pt_intro g
    pt_apply r g w h

theorem short_option :
    CanPT (ALLP (α : Type u) [PRep α] (x : Option α),
      (ALLP (a : α) (_ : x = some a), ShortP a) ⟶ₚ ShortP x) := by
  pt_intro α _ x _
  pt_apply short_split (x = none)
  · pt_intro h; subst x; pt
  · pt_intro h
    obtain ⟨a,rfl⟩ := Option.ne_none_iff_exists'.mp h
    pt

@[pt_rule low] theorem compact_option :
    CanPT (ALLP (α : Type u) [PRep α], CompactP α ⟶ₚ CompactP (Option α)) := by
  pt_intro α _ _ x
  pt_destruct! x with [] [a] <;> pt

@[pt_rule] theorem short_inl :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β] (x : α),
      ShortP x ⟶ₚ ShortP (Sum.inl x : α ⊕ β)) := by
  pt_intro α β _ _ x _
  pt_change ShortTask (Get false ⋏ₚ Get x)
  pt

@[pt_rule] theorem short_inr :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β] (x : β),
      ShortP x ⟶ₚ ShortP (Sum.inr x : α ⊕ β)) := by
  pt_intro α β _ _ x _
  pt_change ShortTask (Get true ⋏ₚ Get x)
  pt

theorem short_sum :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β] (x : α ⊕ β),
      (ALLP (a : α) (_ : x = .inl a), ShortP a) ⟶ₚ
      (ALLP (b : β) (_ : x = .inr b), ShortP b) ⟶ₚ ShortP x) := by
  pt_intro α β _ _ x _ _
  pt_apply short_split (∃ a, x = .inl a)
  · pt_intro h; obtain ⟨a,rfl⟩ := h; pt
  · pt_intro h
    obtain ⟨b,rfl⟩ : ∃ b, x = .inr b := by cases x <;> simp_all
    pt

@[pt_rule low] theorem compact_sum :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β],
      CompactP α ⟶ₚ CompactP β ⟶ₚ CompactP (α ⊕ β)) := by
  pt_intro α β _ _ _ _ x
  pt_destruct! x with [a] [b] <;> pt

end OAI.NumberTheory.Transcendence.PeriodRelations.Polytime
