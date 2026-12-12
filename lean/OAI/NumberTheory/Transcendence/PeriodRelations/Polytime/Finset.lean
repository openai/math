module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Tables
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Finsets, big operators

Related to OAI.NumberTheory.Transcendence.Eff.Multisets, Finsets.
For sums and products it suffices to have a rule computing `List.sum`
or `List.prod` in the type in question.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Polytime

universe u v

theorem bagListPT :
    CanPT (ALLP (α : Type u) [PRep α],
      INPUTP s : Multiset α, FINDP l : List α, (l : Multiset α) = s) := by
  pt_intro α _ s
  pt_change Get s
  pt

@[pt_rule] theorem bag_coe :
    CanPT (ALLP (α : Type u) [PRep α],
      INPUTP l : List α, Get (l : Multiset α)) := by
  pt_intro α _ l
  pt_use l
  · pt
  · rfl

@[pt_rule] theorem bag_zero :
    CanPT (ALLP (α : Type u) [PRep α], Get (0 : Multiset α)) := by
  pt_intro α _
  pt_change Get (([] : List α) : Multiset α)
  pt

@[pt_rule] theorem bag_singleton :
    CanPT (ALLP (α : Type u) [PRep α], INPUTP x : α, Get ({x} : Multiset α)) := by
  pt_intro α _ x
  pt_change Get (([x] : List α) : Multiset α)
  pt

@[pt_rule] theorem bag_cons :
    CanPT (ALLP (α : Type u) [PRep α],
      ApplyP₂ (@Multiset.cons α)) := by
  pt_intro α _ x (s,h)
  pt_obtain l hl := h
  subst s
  pt_change Get ((x::l : List α) : Multiset α)
  pt

@[pt_rule] theorem bag_add :
    CanPT (ALLP (α : Type u) [PRep α],
      ApplyP₂ (fun s t : Multiset α => s + t)) := by
  pt_intro α _ (s,h) (t,k)
  pt_obtain l hl := h
  subst s
  pt_obtain r hr := k
  subst t
  rw [Multiset.coe_add]
  pt

@[pt_rule] theorem bag_card :
    CanPT (ALLP (α : Type u) [PRep α],
      ApplyP (@Multiset.card α)) := by
  pt_intro α _ (s,h)
  pt_obtain l hl := h
  subst s
  rw [Multiset.coe_card]
  pt

@[pt_rule] theorem bag_map :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β],
      INPUTP s : Multiset α, ALLP f : α → β,
      (INPUTP x, ALLP _ : x ∈ s, Get (f x)) ⟶ₚ Get (s.map f)) := by
  pt_intro α β _ _ (s,h) f g
  pt_obtain l hl := h
  subst s
  rw [Multiset.map_coe]
  pt_change INPUTP x, ALLP _ : x ∈ l, Get (f x) at g
  pt

@[pt_rule] theorem bag_dedup :
    CanPT (ALLP (α : Type u) [PRep α] [DecidableEq α],
      EqP α ⟶ₚ INPUTP s : Multiset α, Get s.dedup) := by
  pt_intro α _ _ _ (s,h)
  pt_obtain l hl := h
  subst s
  pt_change Get (l.dedup : Multiset α)
  pt

@[pt_rule] theorem bag_mem :
    CanPT (ALLP (α : Type u) [PRep α],
      EqP α ⟶ₚ INPUTP (s : Multiset α) (x : α), Get (x ∈ s)) := by
  pt_intro α _ _ (s,h) x
  pt_obtain l hl := h
  subst s
  rw [Multiset.mem_coe]
  pt

@[pt_rule] theorem bag_filter :
    CanPT (ALLP (α : Type u) [PRep α],
      INPUTP s : Multiset α, ALLP (p : α → Prop) [DecidablePred p],
      (INPUTP x, ALLP _ : x ∈ s, Get (p x)) ⟶ₚ Get (s.filter p)) := by
  pt_intro α _ (s,h) p _ g
  pt_obtain l hl := h
  subst s
  rw [Multiset.filter_coe]
  pt_change INPUTP x, ALLP _ : x ∈ l, Get (p x) at g
  pt

@[pt_rule] theorem bag_attach :
    CanPT (ALLP (α : Type u) [PRep α],
      ApplyP (@Multiset.attach α)) := by
  pt_intro α _ (s,h)
  pt_obtain l hl := h
  subst s
  pt_change Get (l.attach : Multiset {x // x ∈ l})
  pt

@[pt_rule] theorem bag_join :
    CanPT (ALLP (α : Type u) [PRep α],
      ApplyP (@Multiset.join α)) := by
  pt_intro α _ (s,h)
  pt_obtain l hl := h
  subst s
  pt_obtain lists hp := can_list_choose (Multiset α) (List α)
    (fun t r => (r : Multiset α) = t) l
  · pt
  · pt_intro t _
    pt_apply bagListPT
    pt
  pt_via (lists.flatten : Multiset α)
  · pt
  · clear * - hp
    induction hp with
    | nil => rfl
    | @cons t r l s e _ ih =>
      change ((r ++ s.flatten : List α) : Multiset α) =
        (t ::ₘ (l : Multiset _)).join
      rw [← Multiset.coe_add,ih,Multiset.join_cons,e]

@[pt_rule] theorem bag_sum :
    CanPT (ALLP (α : Type u) [PRep α] [AddCommMonoid α],
      ApplyP (fun l : List α => l.sum) ⟶ₚ ApplyP (fun s : Multiset α => s.sum)) := by
  pt_intro α _ _ _ (s,h)
  pt_obtain l hl := h
  subst s
  rw [Multiset.sum_coe]
  pt

@[pt_rule] theorem bag_prod :
    CanPT (ALLP (α : Type u) [PRep α] [CommMonoid α],
      ApplyP (fun l : List α => l.prod) ⟶ₚ ApplyP (fun s : Multiset α => s.prod)) := by
  pt_intro α _ _ _ (s,h)
  pt_obtain l hl := h
  subst s
  rw [Multiset.prod_coe]
  pt

@[pt_rule] theorem bag_forall :
    CanPT (ALLP (α : Type u) [PRep α],
      INPUTP s : Multiset α, ALLP p : (x : α) → x ∈ s → Prop,
      (INPUTP x, ALLP h, Get (p x h)) ⟶ₚ Get (∀ x h, p x h)) := by
  pt_intro α _ (s,h) p g
  pt_obtain l hl := h
  subst s
  pt_apply list_forall α l p
  · pt
  · pt_apply g pt_stop

@[pt_rule] theorem bag_count :
    CanPT (ALLP (α : Type u) [PRep α] [DecidableEq α],
      EqP α ⟶ₚ ApplyP₂ (fun x (s : Multiset α) => s.count x)) := by
  pt_intro α _ _ _ x s
  rw [Multiset.count_eq_card_filter_eq]
  pt

@[pt_rule] theorem bag_le :
    CanPT (ALLP (α : Type u) [PRep α],
      EqP α ⟶ₚ ApplyP₂ (fun s t : Multiset α => s ≤ t)) := by
  pt_intro α _ _ s t
  classical
  pt_via (∀ x ∈ s, s.count x ≤ t.count x)
  · pt
  · rw [Multiset.le_iff_count]
    refine propext ⟨fun h x => ?_, fun h x _ => h x⟩
    by_cases hx : x ∈ s
    · exact h x hx
    · simp [Multiset.count_eq_zero.mpr hx]

@[pt_rule] theorem bag_eq :
    CanPT (ALLP (α : Type u) [PRep α],
      EqP α ⟶ₚ EqP (Multiset α)) := by
  pt_intro α _ _ s t
  rw [le_antisymm_iff]
  pt

@[pt_rule] theorem bag_bind :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β],
      INPUTP s : Multiset α, ALLP f : α → Multiset β,
      (INPUTP x, ALLP _ : x ∈ s, Get (f x)) ⟶ₚ Get (s.bind f)) := by
  pt_intro α β _ _ s f _
  unfold Multiset.bind
  pt

theorem short_bag :
    CanPT (ALLP (α : Type u) [PRep α] (s : Multiset α),
      Little s.card ⟶ₚ (ALLP (x : α) (_ : x ∈ s), ShortP x) ⟶ₚ ShortP s) := by
  pt_intro α _ s h g w hw
  obtain ⟨l,rfl,hw⟩ := hw
  pt_apply shortListMem α l w hw
  · rw [Multiset.coe_card] at h
    pt
  · pt_apply g pt_stop

@[pt_rule] theorem compact_bag :
    CanPT (ALLP (α : Type u) [PRep α],
      CompactP α ⟶ₚ CompactP (Multiset α)) := by
  pt_intro α _ _ (s,h)
  pt_obtain l hl := h
  subst s
  pt_apply short_bag
  · pt
  · pt_apply gatherShortList α Get l
    · pt
    · pt

/-! ### Finset -/

@[pt_rule] theorem finset_mk :
    CanPT (ALLP (α : Type u) [PRep α],
      ApplyP₂ (@Finset.mk α)) := by
  pt_intro α _ s _
  pt_change Get s
  pt

@[pt_rule] theorem finset_val :
    CanPT (ALLP (α : Type u) [PRep α],
      ApplyP (@Finset.val α)) := by
  pt_intro α _ s
  pt_change Get s
  pt

@[pt_rule] theorem finset_empty :
    CanPT (ALLP (α : Type u) [PRep α],
      Get (@Finset.empty α)) := by
  pt_intro α _
  unfold Finset.empty
  pt

@[pt_rule] theorem finset_cons :
    CanPT (ALLP (α : Type u) [PRep α],
      ApplyP₃ (@Finset.cons α)) := by
  pt_intro α _ x s _
  unfold Finset.cons
  pt

@[pt_rule] theorem finset_card :
    CanPT (ALLP (α : Type u) [PRep α],
      ApplyP (@Finset.card α)) := by
  pt_intro α _ s
  unfold Finset.card
  pt

@[pt_rule] theorem finset_attach :
    CanPT (ALLP (α : Type u) [PRep α],
      ApplyP (@Finset.attach α)) := by
  pt_intro α _ s
  unfold Finset.attach
  pt (full)

@[pt_rule] theorem finset_disjUnion :
    CanPT (ALLP (α : Type u) [PRep α],
      ApplyP₃ (@Finset.disjUnion α)) := by
  pt_intro α _ s t _
  unfold Finset.disjUnion
  pt

@[pt_rule] theorem finset_empty_notation :
    CanPT (ALLP (α : Type u) [PRep α],
      Get (∅ : Finset α)) := by
  pt_intro α _
  pt_change Get (@Finset.empty α)
  pt

@[pt_rule] theorem finset_singleton :
    CanPT (ALLP (α : Type u) [PRep α],
      INPUTP x : α, Get ({x} : Finset α)) := by
  pt_intro α _ x
  pt_change Get ({x} : Multiset α)
  pt

@[pt_rule] theorem finset_to_finset :
    CanPT (ALLP (α : Type u) [PRep α] [DecidableEq α],
      EqP α ⟶ₚ ApplyP (@Multiset.toFinset α _)) := by
  pt_intro α _ _ _ s
  unfold Multiset.toFinset
  pt

@[pt_rule] theorem finset_list_to_finset :
    CanPT (ALLP (α : Type u) [PRep α] [DecidableEq α],
      EqP α ⟶ₚ ApplyP (@List.toFinset α _)) := by
  pt_intro α _ _ _ l
  unfold List.toFinset
  pt

@[pt_rule] theorem finset_eq :
    CanPT (ALLP (α : Type u) [PRep α],
      EqP α ⟶ₚ EqP (Finset α)) := by
  pt_intro α _ _ s t
  rw [← Finset.val_inj]
  pt

@[pt_rule] theorem finset_mem :
    CanPT (ALLP (α : Type u) [PRep α],
      EqP α ⟶ₚ INPUTP (x : α) (s : Finset α), Get (x ∈ s)) := by
  pt_intro α _ _ x s
  pt_change Get (x ∈ s.val)
  pt

@[pt_rule] theorem finset_image :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β] [DecidableEq β],
      EqP β ⟶ₚ INPUTP s : Finset α, ALLP f : α → β,
      (INPUTP x, ALLP _ : x ∈ s, Get (f x)) ⟶ₚ Get (s.image f)) := by
  pt_intro α β _ _ _ _ s f g
  pt_change INPUTP x, ALLP _ : x ∈ s.val, Get (f x) at g
  unfold Finset.image
  pt

@[pt_rule] theorem finset_map :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β],
      INPUTP s : Finset α, ALLP f : α ↪ β,
      (INPUTP x, ALLP _ : x ∈ s, Get (f x)) ⟶ₚ Get (s.map f)) := by
  pt_intro α β _ _ s f g
  pt_change INPUTP x, ALLP _ : x ∈ s.val, Get (f x) at g
  unfold Finset.map
  pt

@[pt_rule] theorem finset_filter :
    CanPT (ALLP (α : Type u) [PRep α],
      INPUTP s : Finset α, ALLP (p : α → Prop) [DecidablePred p],
      (INPUTP x, ALLP _ : x ∈ s, Get (p x)) ⟶ₚ Get (s.filter p)) := by
  pt_intro α _ s p _ g
  pt_change INPUTP x, ALLP _ : x ∈ s.val, Get (p x) at g
  unfold Finset.filter
  pt

@[pt_rule] theorem finset_sum :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β] [AddCommMonoid β],
      ApplyP (fun l : List β => l.sum) ⟶ₚ
      INPUTP s : Finset α, ALLP f : α → β,
      (INPUTP x, ALLP _ : x ∈ s, Get (f x)) ⟶ₚ Get (s.sum f)) := by
  pt_intro α β _ _ _ _ s f g
  pt_change INPUTP x, ALLP _ : x ∈ s.val, Get (f x) at g
  unfold Finset.sum
  pt

@[pt_rule] theorem finset_prod :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β] [CommMonoid β],
      ApplyP (fun l : List β => l.prod) ⟶ₚ
      INPUTP s : Finset α, ALLP f : α → β,
      (INPUTP x, ALLP _ : x ∈ s, Get (f x)) ⟶ₚ Get (s.prod f)) := by
  pt_intro α β _ _ _ _ s f g
  pt_change INPUTP x, ALLP _ : x ∈ s.val, Get (f x) at g
  unfold Finset.prod
  pt

@[pt_rule] theorem finset_forall :
    CanPT (ALLP (α : Type u) [PRep α],
      INPUTP s : Finset α, ALLP p : (x : α) → x ∈ s → Prop,
      (INPUTP x, ALLP h, Get (p x h)) ⟶ₚ Get (∀ x h, p x h)) := by
  pt_intro α _ s p g
  pt_apply bag_forall α s.val p
  · pt
  · pt_apply g pt_stop

@[pt_rule] theorem finset_union :
    CanPT (ALLP (α : Type u) [PRep α] [DecidableEq α],
      EqP α ⟶ₚ INPUTP s t : Finset α, Get (s ∪ t)) := by
  pt_intro α _ _ _ s t
  pt_via (s.val + t.val).toFinset
  · pt
  · ext; simp

@[pt_rule] theorem finset_inter :
    CanPT (ALLP (α : Type u) [PRep α] [DecidableEq α],
      EqP α ⟶ₚ INPUTP s t : Finset α, Get (s ∩ t)) := by
  pt_intro α _ _ _ s t
  pt_via s.filter (· ∈ t)
  · pt
  · ext; simp

@[pt_rule] theorem finset_sdiff :
    CanPT (ALLP (α : Type u) [PRep α] [DecidableEq α],
      EqP α ⟶ₚ INPUTP s t : Finset α, Get (s \ t)) := by
  pt_intro α _ _ _ s t
  pt_via s.filter (· ∉ t)
  · pt
  · ext; simp

@[pt_rule] theorem finset_erase :
    CanPT (ALLP (α : Type u) [PRep α] [DecidableEq α],
      EqP α ⟶ₚ INPUTP (s : Finset α) (t : α), Get (s.erase t)) := by
  pt_intro α _ _ _ s t
  pt_via s.filter (· ≠ t)
  · pt
  · ext; simp [and_comm]

@[pt_rule] theorem finset_insert :
    CanPT (ALLP (α : Type u) [PRep α] [DecidableEq α],
      EqP α ⟶ₚ INPUTP (s : Finset α) (t : α), Get (insert t s)) := by
  pt_intro α _ _ _ s t
  pt_via {t} ∪ s
  · pt
  · ext; simp

@[pt_rule] theorem finset_exists_proof :
    CanPT (ALLP (α : Type u) [PRep α],
      INPUTP s : Finset α, ALLP p : (x : α) → x ∈ s → Prop,
      (INPUTP x, ALLP h, Get (p x h)) ⟶ₚ Get (∃ x h, p x h)) := by
  pt_intro α _ s p _
  pt_via (¬ ∀ x h, ¬ p x h)
  · pt
  · simp

@[pt_rule] theorem finset_exists :
    CanPT (ALLP (α : Type u) [PRep α],
      INPUTP s : Finset α, ALLP p : α → Prop,
      (INPUTP x, ALLP _ : x ∈ s, Get (p x)) ⟶ₚ Get (∃ x ∈ s, p x)) := by
  pt_intro α _ s p _
  pt_via (∃ x, ∃ _ : x ∈ s, p x)
  · pt
  · simp

@[pt_rule] theorem finset_subset :
    CanPT (ALLP (α : Type u) [PRep α],
      EqP α ⟶ₚ INPUTP s t : Finset α, Get (s ⊆ t)) := by
  pt_intro α _ _ s t
  pt_change Get (∀ x ∈ s, x ∈ t)
  pt

@[pt_rule] theorem finset_nonempty :
    CanPT (ALLP (α : Type u) [PRep α],
      INPUTP s : Finset α, Get s.Nonempty) := by
  pt_intro α _ s
  rw [← Finset.card_pos]
  pt

@[pt_rule] theorem finset_univ :
    CanPT (ALLP (α : Type u) [PRep α] [Fintype α],
      EnumP α ⟶ₚ Get (Finset.univ : Finset α)) := by
  pt_intro α _ _ e
  pt_obtain l hl := e
  have nd : (l : Multiset α).Nodup := hl.1
  pt_via (Finset.mk (l : Multiset α) nd)
  · pt_change Get (l : Multiset α)
    pt
  · ext x
    simp [hl.2]

@[pt_rule] theorem finset_biUnion :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β] [DecidableEq β],
      EqP β ⟶ₚ INPUTP s : Finset α, ALLP f : α → Finset β,
      (INPUTP x, ALLP _ : x ∈ s, Get (f x)) ⟶ₚ Get (s.biUnion f)) := by
  pt_intro α β _ _ _ _ s f g
  pt_change INPUTP x, ALLP _ : x ∈ s.val, Get (f x) at g
  unfold Finset.biUnion
  pt

@[pt_rule] theorem bag_product :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β],
      INPUTP (s : Multiset α) (t : Multiset β), Get (s ×ˢ t)) := by
  pt_intro α β _ _ s t
  pt_change Get (s.bind fun x => t.map (Prod.mk x))
  pt

@[pt_rule] theorem finset_product :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β],
      INPUTP (s : Finset α) (t : Finset β), Get (s ×ˢ t)) := by
  pt_intro α β _ _ s t
  pt_change Get (s.val ×ˢ t.val)
  pt

@[pt_rule] theorem finset_range : CanPT (ApplyP Finset.range) := by
  pt_intro n
  pt_change Get (List.range n : Multiset ℕ)
  pt

theorem finsetListPT :
    CanPT (ALLP (α : Type u) [PRep α], INPUTP s : Finset α,
      FINDP l : List α, (l : Multiset α) = s.val) := by
  pt_intro α _ s
  pt_change Get s
  pt

theorem searchFinset :
    CanPT (ALLP (α : Type u) [PRep α],
      INPUTP s : Finset α, ALLP (p : α → Prop) (_ : ∃ x ∈ s, p x),
      (INPUTP x, ALLP _ : x ∈ s, Get (p x)) ⟶ₚ FINDP x, x ∈ s ∧ p x) := by
  pt_intro α _ s p h g
  rcases s with ⟨s,hs⟩
  pt_obtain l hl := finsetListPT α ⟨s,hs⟩
  · pt
  change _ = s at hl
  subst s
  pt_apply searchList α l p h
  · pt
  · pt_apply g pt_stop

@[pt_rule] theorem enum_finset :
    CanPT (ALLP (α : Type u) [PRep α],
      INPUTP s : Finset α, EnumP ↥s) := by
  pt_intro α _ s
  pt_obtain l hl := finsetListPT ↥s s.attach
  · pt
  pt_use l
  · pt
  · have e : l.Nodup := by
      change (l : Multiset ↥s).Nodup
      rw [hl]
      exact s.attach.nodup
    refine ⟨e, fun x => ?_⟩
    change x ∈ (l : Multiset ↥s)
    rw [hl]; exact Finset.mem_attach _ _

@[pt_rule] theorem sup'_finset :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β] [LinearOrder β],
      ApplyP₂ (fun x y : β => x ≤ y) ⟶ₚ
      INPUTP s : Finset α, ALLP (h : s.Nonempty) (f : α → β),
      (INPUTP x, ALLP _ : x ∈ s, Get (f x)) ⟶ₚ Get (s.sup' h f)) := by
  pt_intro α β _ _ _ _ s h f _
  have ex : ∃ x ∈ s, ∀ y ∈ s, f y ≤ f x := by
    obtain ⟨x,hx,e⟩ := Finset.exists_mem_eq_sup' h f
    exact ⟨x,hx,(Finset.sup'_le_iff h f).mp e.le⟩
  pt_obtain x hx := searchFinset α s (fun x => ∀ y ∈ s, f y ≤ f x) ex
  · pt
  · pt
  obtain ⟨hx,H⟩ := hx
  pt_via f x
  · pt
  · exact le_antisymm (Finset.le_sup' f hx) ((Finset.sup'_le_iff h f).mpr H)

@[pt_rule] theorem nat_sup_finset :
    CanPT (ALLP (α : Type u) [PRep α],
      INPUTP s : Finset α, ALLP f : α → ℕ,
      (INPUTP x, ALLP _ : x ∈ s, Get (f x)) ⟶ₚ Get (s.sup f)) := by
  pt_intro α _ s f _
  pt_cases h : s.Nonempty
  · pt
  · rw [← Finset.sup'_eq_sup h]
    pt
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sup_empty]
    pt

theorem short_finset :
    CanPT (ALLP (α : Type u) [PRep α] (s : Finset α),
      Little s.card ⟶ₚ (ALLP (x : α) (_ : x ∈ s), ShortP x) ⟶ₚ ShortP s) := by
  pt_intro α _ s
  pt_apply short_bag α s.val pt_stop

@[pt_rule] theorem compact_finset :
    CanPT (ALLP (α : Type u) [PRep α],
      CompactP α ⟶ₚ CompactP (Finset α)) := by
  pt_intro α _ _ s
  pt_change ShortP s.val
  pt

theorem little_sup_hidden :
    CanPT (ALLP (α : Type u) (s : Finset α) (f : α → ℕ),
      (ALLP (x : α) (_ : x ∈ s), Little (f x)) ⟶ₚ Little (s.sup f)) := by
  pt_intro α s f h
  pt_apply via_boundPT ↥s (fun x => f x) (s.sup f) pt_arrow
    (fun _ g => Finset.sup_le fun x hx => g ⟨x,hx⟩)
  pt_intro x
  pt_apply h x.val x.property

@[pt_rule] theorem little_sup :
    CanPT (ALLP (α : Type u) [PRep α],
      INPUTP s : Finset α, ALLP f : α → ℕ,
      (INPUTP x, ALLP _ : x ∈ s, Little (f x)) ⟶ₚ Little (s.sup f)) := by
  pt_intro α _ s f h
  pt_apply little_sup_hidden α s f
  pt_intro x hx
  pt_apply gatherEnum ↥s (fun _ => Unit) (fun x _ => f x) ⟨x,hx⟩ ()
  · pt
  · pt_intro y _
    pt_apply h y.val y.property
    pt

@[pt_rule] theorem little_sum :
    CanPT (ALLP (α : Type u) [PRep α],
      INPUTP s : Finset α, ALLP f : α → ℕ,
      (INPUTP x, ALLP _ : x ∈ s, Little (f x)) ⟶ₚ Little (s.sum f)) := by
  pt_intro α _ s f _
  pt_apply little_le _ (s.card * s.sup f) pt_arrow (by
    calc
      _ ≤ ∑ _x ∈ s, s.sup f := Finset.sum_le_sum fun _ h => Finset.le_sup h
      _ = _ := by simp)
  pt

end OAI.NumberTheory.Transcendence.PeriodRelations.Polytime
