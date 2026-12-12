module

public import OAI.NumberTheory.Transcendence.Eff.DataOps

/-!
# Computation on lists

Effectiveness of a range of standard list operations, including membership-
bounded quantifiers. Also some list-choice lemmas.
-/

public section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

/-! ### Accessors -/

@[effect] theorem can_list_length :
    Can (ALL (α : Type u) [ERep α], getE (@List.length α)) := by
  eff_intro α _ (l,h)
  eff_apply h eff_fst

@[effect] theorem can_list_get :
    Can (ALL (α : Type u) [ERep α], getE (@List.get α)) := by
  eff_intro α _ (l,h)
  eff_apply h eff_snd

@[effect] theorem can_list_getElem :
    Can (ALL (α : Type u) [ERep α],
      getE (fun (l : List α) (i : ℕ) (h : i < l.length) => l[i])) := by
  eff_intro α _ l i h
  eff_change getE (l.get ⟨i,h⟩)
  eff

@[effect] theorem can_list_getElem? :
    Can (ALL (α : Type u) [ERep α],
      getE (fun (l : List α) (i : ℕ) => l[i]?)) := by
  eff_intro α _ l i
  eff_cases h : i < l.length
  · eff
  · rw [List.getElem?_eq_getElem h]
    eff
  · rw [List.getElem?_eq_none (le_of_not_gt h)]
    eff

@[effect] theorem can_list_getElem_fin :
    Can (ALL (α : Type u) [ERep α] (n : ℕ),
      getE (fun (l : List α) (i : Fin n) (h : i.val < l.length) => l[i]'h)) := by
  eff_intro α _ n l i h
  eff_change getE (l[i.val])
  eff

@[effect] theorem can_list_getElem?_fin :
    Can (ALL (α : Type u) [ERep α] (n : ℕ),
      getE (fun (l : List α) (i : Fin n) => l[i]?)) := by
  eff_intro α _ n l i
  eff_change getE (l[i.val]?)
  eff

@[effect] theorem can_list_getElem! :
    Can (ALL (α : Type u) [ERep α] [Inhabited α],
      getE (default : α) ⟶ₑ getE (fun (l : List α) (i : ℕ) => l[i]!)) := by
  eff_intro α _ _ _ l i
  rw [List.getElem!_eq_getElem?_getD]
  eff


/-- Compute a list via length and indexed access. -/
theorem can_list :
    Can (ALL (α : Type u) [ERep α] (l : List α),
      getE l.length ⟶ₑ (INPUT i : ℕ, ALL h : i < l.length, getE (l[i]'h)) ⟶ₑ getE l) := by
  eff_intro α _ l _ g
  eff_change getE l.length ∧ₑ getE l.get
  eff_split
  · eff
  eff_intro i
  eff_apply g i.val i.isLt
  eff

/-! ### Constructors -/

@[effect] theorem can_list_nil :
    Can (ALL (α : Type u) [ERep α], getE (@List.nil α)) := by
  eff_intro α _
  eff_apply can_list
  · simp; eff
  eff_intro i h
  eff_abort
  simp at h

@[effect] theorem can_list_cons :
    Can (ALL (α : Type u) [ERep α], getE (@List.cons α)) := by
  eff_intro α _ x l
  eff_apply can_list
  · rw [List.length_cons]; eff
  eff_intro i h
  rw [List.getElem_cons]
  eff

@[effect] theorem can_list_head :
    Can (ALL (α : Type u) [ERep α], getE (@List.head α)) := by
  eff_intro α _ l h
  rw [List.head_eq_getElem]
  eff

@[effect] theorem can_list_tail :
    Can (ALL (α : Type u) [ERep α], getE (@List.tail α)) := by
  eff_intro α _ l
  eff_apply can_list
  · rw [List.length_tail]
    eff
  eff_intro i h
  rw [List.getElem_tail]
  eff

@[effect] theorem can_list_eq_nil :
    Can (ALL (α : Type u) [ERep α],
      getE (fun l : List α => l = [])) := by
  eff_intro α _ l
  eff_via l.length = 0
  · eff
  · simp

@[effect] theorem can_list_nil_eq :
    Can (ALL (α : Type u) [ERep α],
      getE (fun l : List α => [] = l)) := by
  eff_intro α _ l
  rw [eq_comm]
  eff

@[effect] theorem splitOn_list :
    Can (ALL (α : Type u) [ERep α], INPUT l : List α, ALL A,
      eCase (ALL _ : l = [], A) ⟶ₑ
      eCase (INPUT (x : α) (xs : List α), ALL _ : l = x :: xs, A) ⟶ₑ
      splitOnE l A) := by
  eff_intro α _ l A nil cons
  eff_change A
  eff_cases h : l = []
  · eff
  · eff_apply nil h
  · eff_apply cons (l.head h) l.tail (by simp) <;> eff

theorem can_list_induction :
    Can (ALL (α : Type u) [ERep α] (A : List α → ETask),
      A [] ⟶ₑ (INPUT (x : α) (xs : List α), A xs ⟶ₑ A (x :: xs)) ⟶ₑ
      INPUT l, A l) := by
  eff_intro α _ A nil cons
  eff_rec ih on l => l.length
  eff_destruct! l with [] [x xs]
  · eff
  · eff_apply cons x xs
    · eff
    · eff
    eff_apply ih xs (by simp)
    eff

@[effect] theorem can_list_rec :
    Can (ALL (α : Type u) (β : List α → Type v)
      [ERep α] [∀ l, ERep (β l)], getE (@List.rec α β)) := by
  eff_intro α β _ _ n c
  eff_apply can_list_induction α (fun l => getE (@List.rec α β n c l))
  · eff_change getE n
    eff
  eff_intro x xs _
  eff_change getE (c x xs (@List.rec α β n c xs))
  eff

@[effect] theorem can_list_ofFn :
    Can (ALL (α : Type u) [ERep α], INPUT n, getE (@List.ofFn α n)) := by
  eff_intro α _ n f
  eff_apply can_list
  · rw [List.length_ofFn]
    eff
  eff_intro i h
  rw [List.getElem_ofFn]
  eff

@[effect] theorem can_list_foldr :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@List.foldr α β)) := by
  eff_intro α β _ _ f b
  eff_apply can_list_induction
  · rw [List.foldr]
    eff
  eff_intro x xs _
  rw [List.foldr]
  eff

/-- On an algorithm goal binding a list input, split into nil and cons
cases, with a hypothesis for the tail in the latter. -/
macro &"eff_list_induction " x:Lean.binderIdent xs:Lean.binderIdent ih:Lean.binderIdent : tactic =>
  `(tactic|
    (eff_apply can_list_induction
     swap
     eff_intro $x:binderIdent $xs:binderIdent $ih:binderIdent
     swap))

@[effect] theorem can_list_foldl :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@List.foldl α β)) := by
  eff_intro α β _ _ f
  eff_rec ih on a l => l.length
  eff_destruct! l with [] [x xs]
  · rw [List.foldl]
    eff
  rw [List.foldl]
  eff_apply ih (f a x) xs (by simp) <;> eff

@[effect] theorem can_list_map :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@List.map α β)) := by
  eff_intro α β _ _ f
  eff_list_induction x xs _ <;> rw [List.map] <;> eff

@[effect] theorem can_list_append :
    Can (ALL (α : Type u) [ERep α],
      getE (@List.append α)) := by
  eff_intro α _
  eff_list_induction x xs _ <;> eff_intro ys <;> rw [List.append] <;> eff

@[effect] theorem can_list_append_notation :
    Can (ALL (α : Type u) [ERep α], getE (fun l l' : List α => l ++ l')) :=
  can_list_append

@[effect] theorem can_list_flatten :
    Can (ALL (α : Type u) [ERep α],
      getE (@List.flatten α)) := by
  eff_intro α _
  eff_list_induction x xs _ <;> rw [List.flatten] <;> eff

@[effect] theorem can_list_flatMap :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@List.flatMap α β)) := by
  eff_expand List.flatMap
  eff

@[effect] theorem can_list_reverseAux :
    Can (ALL (α : Type u) [ERep α],
      getE (@List.reverseAux α)) := by
  eff_intro α _
  eff_list_induction x xs _ <;> eff_intro ys <;> rw [List.reverseAux] <;> eff

@[effect] theorem can_list_reverse :
    Can (ALL (α : Type u) [ERep α],
      getE (@List.reverse α)) := by
  eff_expand List.reverse
  eff

@[effect] theorem can_list_filterMap :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@List.filterMap α β)) := by
  eff_intro α β _ _ f
  eff_list_induction x xs _ <;> rw [List.filterMap] <;> eff_expand <;> eff

@[effect] theorem can_list_filter :
    Can (ALL (α : Type u) [ERep α],
      getE (@List.filter α)) := by
  eff_intro α _ p
  eff_list_induction x xs _ <;> rw [List.filter] <;> eff_expand <;> eff

@[effect] theorem can_list_any :
    Can (ALL (α : Type u) [ERep α],
      getE (@List.any α)) := by
  eff_intro α _
  eff_list_induction x xs _ <;> eff_intro p <;> rw [List.any] <;> eff

@[effect] theorem can_list_all :
    Can (ALL (α : Type u) [ERep α],
      getE (@List.all α)) := by
  eff_intro α _
  eff_list_induction x xs _ <;> eff_intro p <;> rw [List.all] <;> eff

@[effect] theorem can_list_find? :
    Can (ALL (α : Type u) [ERep α],
      getE (@List.find? α)) := by
  eff_intro α _ p
  eff_list_induction x xs _ <;> rw [List.find?] <;> eff_expand <;> eff

@[effect] theorem can_list_findSome? :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@List.findSome? α β)) := by
  eff_intro α β _ _ f
  eff_list_induction x xs _ <;> rw [List.findSome?] <;> eff_expand <;> eff

@[effect] theorem can_list_findIdx :
    Can (ALL (α : Type u) [ERep α],
      getE (@List.findIdx α)) := by
  eff_intro α _ p
  eff_list_induction x xs _ <;> simp only [List.findIdx_cons, List.findIdx_nil] <;> eff

@[effect] theorem can_list_takeWhile :
    Can (ALL (α : Type u) [ERep α],
      getE (@List.takeWhile α)) := by
  eff_intro α _ p
  eff_list_induction x xs _ <;> rw [List.takeWhile] <;> eff_expand <;> eff

@[effect] theorem can_list_dropWhile :
    Can (ALL (α : Type u) [ERep α],
      getE (@List.dropWhile α)) := by
  eff_intro α _ p
  eff_list_induction x xs _ <;> rw [List.dropWhile] <;> eff_expand <;> eff

@[effect] theorem can_list_isEmpty :
    Can (ALL (α : Type u) [ERep α],
      getE (@List.isEmpty α)) := by
  eff_expand List.isEmpty
  eff

@[effect] theorem can_list_head? :
    Can (ALL (α : Type u) [ERep α],
      getE (@List.head? α)) := by
  eff_expand List.head?
  eff

@[effect] theorem can_list_headD :
    Can (ALL (α : Type u) [ERep α],
      getE (@List.headD α)) := by
  eff_expand List.headD
  eff

@[effect] theorem can_list_getD :
    Can (ALL (α : Type u) [ERep α],
      getE (@List.getD α)) := by
  eff_expand List.getD
  eff

--------------------
-- Computation lemmas via length and getElem.

local macro "buildList " len:ident ppSpace elt:ident : tactic =>
  `(tactic|
    (eff_apply can_list
     · rw [$len:ident]; eff
     · eff_intro _ _
       rw [$elt:ident]; eff))

@[effect] theorem can_list_drop :
    Can (ALL (α : Type u) [ERep α],
      getE (@List.drop α)) := by
  eff_intro _ _ n l
  buildList List.length_drop List.getElem_drop

@[effect] theorem can_list_take :
    Can (ALL (α : Type u) [ERep α],
      getE (@List.take α)) := by
  eff_intro _ _ n l
  buildList List.length_take List.getElem_take

@[effect] theorem can_list_zipWith :
    Can (ALL (α : Type u) (β : Type v) (γ : Type w) [ERep α] [ERep β] [ERep γ],
      getE (@List.zipWith α β γ)) := by
  eff_intro _ _ _ _ _ _ f l r
  buildList List.length_zipWith List.getElem_zipWith

@[effect] theorem can_list_dropLast :
    Can (ALL (α : Type u) [ERep α],
      getE (@List.dropLast α)) := by
  eff_intro _ _ l
  buildList List.length_dropLast List.getElem_dropLast

@[effect] theorem can_list_modify :
    Can (ALL (α : Type u) [ERep α],
      getE (@List.modify α)) := by
  eff_intro _ _ l i f
  buildList List.length_modify List.getElem_modify

@[effect] theorem can_list_set :
    Can (ALL (α : Type u) [ERep α],
      getE (@List.set α)) := by
  eff_intro _ _ l i x
  buildList List.length_set List.getElem_set

@[effect] theorem can_list_mapIdx :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@List.mapIdx α β)) := by
  eff_intro _ _ _ _ f l
  buildList List.length_mapIdx List.getElem_mapIdx

@[effect] theorem can_list_zipIdx :
    Can (ALL (α : Type u) [ERep α],
      getE (@List.zipIdx α)) := by
  eff_intro _ _ l i
  buildList List.length_zipIdx List.getElem_zipIdx

@[effect] theorem can_list_replicate :
    Can (ALL (α : Type u) [ERep α],
      getE (@List.replicate α)) := by
  eff_intro _ _ n x
  buildList List.length_replicate List.getElem_replicate

@[effect] theorem can_list_eraseIdx :
    Can (ALL (α : Type u) [ERep α],
      getE (@List.eraseIdx α)) := by
  eff_intro _ _ l i
  buildList List.length_eraseIdx List.getElem_eraseIdx

@[effect] theorem can_list_insertIdx :
    Can (ALL (α : Type u) [ERep α],
      getE (@List.insertIdx α)) := by
  eff_intro _ _ l i x
  buildList List.length_insertIdx List.getElem_insertIdx

@[effect] theorem can_list_attach :
    Can (ALL (α : Type u) [ERep α],
      getE (@List.attach α)) := by
  eff_intro _ _ l
  buildList List.length_attach List.getElem_attach

@[effect] theorem can_list_range :
    Eff List.range := by
  eff_intro n
  buildList List.length_range List.getElem_range

@[effect] theorem can_list_range' :
    Eff @List.range' := by
  eff_intro s n k
  buildList List.length_range' List.getElem_range'

@[effect] theorem can_list_finRange :
    Eff List.finRange := by
  eff_intro n
  buildList List.length_finRange List.getElem_finRange

@[effect] theorem can_list_attachWith :
    Can (ALL (α : Type u) [ERep α], INPUT l : List α,
      ALL (p : α → Prop) (h : ∀ x ∈ l, p x),
      getE (l.attachWith p h)) := by
  eff_intro α _ l p h
  buildList List.length_attachWith List.getElem_attachWith

@[effect] theorem can_list_pmap :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β] (p : α → Prop),
      getE (List.pmap (β := β) (P := p))) := by
  eff_intro α β _ _ p f l h
  buildList List.length_pmap List.getElem_pmap

@[effect] theorem can_list_unattach :
    Can (ALL (α : Type u) [ERep α] (p : α → Prop),
      getE (@List.unattach α p)) := by
  eff_expand List.unattach
  eff

--------------------

@[effect] theorem can_list_getLast :
    Can (ALL (α : Type u) [ERep α],
      getE (@List.getLast α)) := by
  eff_intro α _ l h
  rw [List.getLast_eq_getElem]
  eff

@[effect] theorem can_list_getLast? :
    Can (ALL (α : Type u) [ERep α],
      getE (@List.getLast? α)) := by
  eff_intro α _ l
  rw [List.getLast?_eq_getElem?]
  eff

@[effect] theorem can_list_getLastD :
    Can (ALL (α : Type u) [ERep α],
      getE (@List.getLastD α)) := by
  eff_expand List.getLastD
  eff

@[effect] theorem can_list_zip :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@List.zip α β)) := by
  eff_expand List.zip
  eff

@[effect] theorem can_list_product :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@List.product α β)) := by
  eff_expand List.product
  eff

@[effect] theorem can_list_sigma :
    Can (ALL (α : Type u) (β : α → Type v) [ERep α] [∀ x, ERep (β x)],
      getE (@List.sigma α β)) := by
  eff_expand List.sigma
  eff

@[effect] theorem can_option_toList :
    Can (ALL (α : Type u) [ERep α], getE (@Option.toList α)) := by
  eff_expand Option.toList
  eff

/-! ### Equality, membership, bounded quantification -/

@[effect] theorem can_list_eq :
    Can (ALL (α : Type u) [ERep α],
      decEqE α ⟶ₑ decEqE (List α)) := by
  eff_intro α _ _ xs ys
  rw [List.ext_get_iff]
  eff

@[effect] theorem can_list_mem :
    Can (ALL (α : Type u) [ERep α],
      decEqE α ⟶ₑ getE (fun (x : α) (l : List α) => x ∈ l)) := by
  eff_intro α _ _ x l
  rw [List.mem_iff_get]
  eff

@[effect] theorem can_list_forall :
    Can (ALL (α : Type u) [ERep α], INPUT l : List α,
      getE (fun p : ∀ x, x ∈ l → Prop => ∀ x h, p x h)) := by
  eff_intro α _ l p
  eff_via ∀ i, p (l.get i) (List.get_mem _ _)
  · eff
  · apply propext
    exact ⟨fun a x h => by obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h; exact a i,
      fun a _ => a _ _⟩

@[effect] theorem can_list_exists_proof :
    Can (ALL (α : Type u) [ERep α], INPUT l : List α,
      getE (fun p : ∀ x, x ∈ l → Prop => ∃ x h, p x h)) := by
  eff_intro α _ l p
  eff_via ¬ ∀ x h, ¬ p x h
  · eff
  · simp

@[effect] theorem can_list_exists :
    Can (ALL (α : Type u) [ERep α], INPUT l : List α, ALL p : α → Prop,
      (INPUT x, ALL _ : x ∈ l, getE (p x)) ⟶ₑ getE (∃ x ∈ l, p x)) := by
  eff_intro α _ l p _
  eff_via ∃ x, ∃ _ : x ∈ l, p x
  · eff
  · simp

@[effect] theorem can_list_pairwise :
    Can (ALL (α : Type u) [ERep α], getE (@List.Pairwise α)) := by
  eff_intro α _ R l
  rw [List.pairwise_iff_get]
  eff

@[effect] theorem can_list_nodup :
    Can (ALL (α : Type u) [ERep α], decEqE α ⟶ₑ getE (@List.Nodup α)) := by
  unfold List.Nodup
  eff

@[effect] theorem can_list_subset :
    Can (ALL (α : Type u) [ERep α],
      decEqE α ⟶ₑ getE (fun l r : List α => l ⊆ r)) := by
  eff_intro α _ _ l r
  eff_change getE (∀ x ∈ l, x ∈ r)
  eff


/-! ### Countable choice

We can bring `SOME` through input quantifiers for natural numbers (or
any indexing equivalent to natural number inputs, e.g. Fin). In general
one can't assume such a law: the witness could depend on runtime details
of the argument supplied. For natural numbers we reduce to a canonical
runtime argument, then fix witnesses.
-/

/-- Indexable: representation equivalent to a natural number index function
(not necessarily injective). -/
@[expose] noncomputable def indexable (α : Sort u) [ERep α] : ETask :=
  SOME i : α → ℕ, getE i ∧ₑ (ALL x, getE (i x) ⟶ₑ getE x)

theorem can_choose_index :
    Can (ALL (α : Sort u) (i : α → ℕ) (β : α → Sort v) (A : ∀ x, β x → ETask),
      (ALL x, getE (i x) ⟶ₑ SOME y, A x y) ⟶ₑ
      SOME f : ∀ x, β x, ALL x, getE (i x) ⟶ₑ A x (f x)) := by
  obtain ⟨c, hc, spec⟩ := closeNat
    (partrec_feedNat (partrec_ueval.comp .fst (.const 0)) .snd).to₂
  obtain ⟨c',hc'⟩ := exists_ueval hc
  refine ⟨Part.some (Encodable.encode c'), ?_⟩
  intro α i β A arg ha
  have h (x : α) : ∃ y, Solves (A x y) (feedNat (ueval arg.num 0) (i x)) := by
    rw [arg.spec]
    exact solves_feedNat (ha x)

  rw [callE_some, ueval_encode, show c'.eval arg.num = _ from hc' arg.num]
  exact ⟨fun x => (h x).choose, fun x => spec _ _ _ (h x).choose_spec⟩

theorem can_choose :
    Can (ALL (α : Sort u) [ERep α] (β : α → Sort v) (A : ∀ x, β x → ETask),
      indexable α ⟶ₑ (INPUT x, SOME y, A x y) ⟶ₑ
      SOME f : ∀ x, β x, INPUT x, A x (f x)) := by
  eff_intro α _ β A ix g
  eff_obtain i (enc) := ix
  eff_obtain f (alg) := can_choose_index α i β A
  · eff_intro x _
    eff_apply g x
    eff_apply enc eff_snd x
    eff
  eff_use f
  eff_intro x
  eff_apply alg x
  eff_apply enc eff_fst x
  eff

theorem can_choose_spec :
    Can (ALL (α : Sort u) [ERep α] (β : α → Sort v) (p : ∀ x, β x → Prop)
      (A : ∀ x, β x → ETask),
      indexable α ⟶ₑ (INPUT x, SOME y, ensureE (p x y) (A x y)) ⟶ₑ
      SOME f : ∀ x, β x, ensureE (∀ x, p x (f x)) (INPUT x, A x (f x))) := by
  eff_intro α _ β p A _ g
  eff_obtain f (alg) := can_choose α (fun x => Subtype (p x)) (fun x y => A x y.val)
  · eff
  · eff_intro x
    eff_obtain y hy (h) := g x
    · eff
    eff_use ⟨y, hy⟩
    eff_apply h
  eff_use fun x => (f x).val
  eff_split
  · eff_apply alg
  · exact fun x => (f x).property

theorem can_choose_find :
    Can (ALL (α : Sort u) [ERep α] (β : α → Type v) [∀ x, ERep (β x)] (p : ∀ x, β x → Prop),
      indexable α ⟶ₑ (INPUT x, FIND y, p x y) ⟶ₑ
      FIND f : ∀ x, β x, ∀ x, p x (f x)) := by
  eff_intro α _ β _ p _ g
  eff_apply can_choose_spec α β p (fun _ y => getE y)
  · eff
  · eff_apply g

@[effect] theorem can_index_nat : Can (indexable ℕ) := by
  eff_use id
  unfold id
  eff

@[effect] theorem can_index_fin : Can (ALL n, indexable (Fin n)) := by
  eff_intro n
  eff_use Fin.val
  eff_split
  · eff
  eff_intro x _
  eff_change getE x.val
  eff

@[effect] theorem can_index_proof : Can (ALL p : Prop, indexable p) := by
  eff_intro p
  eff_use fun _ => 0
  eff

/-- A similar choice principle for ALL (trivial). -/
theorem can_choose_all :
    Can (ALL (α : Sort u) (β : α → Sort v) (A : ∀ x, β x → ETask),
      (ALL x, SOME y, A x y) ⟶ₑ
      SOME f : ∀ x, β x, ALL x, A x (f x)) := by
  eff_intro α β A h
  -- For given realizer r: (∀ x ∃ y, Solves ... r) → ∃ f, ∀ x, Solves ... r
  have eqn : (SOME f : ∀ x, β x, ALL x, A x (f x)) = (ALL x, SOME y, A x y) := by
    unfold eAll eSome
    apply congrArg ETask.mk
    funext r
    exact propext (@Classical.skolem α β (fun x y => Solves (A x y) r)).symm
  rw [eqn]
  eff_apply h

/-! ### Making choices on a list -/

theorem can_list_choose :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β]
      (p : α → β → Prop), INPUT l : List α,
      (INPUT x, ALL _ : x ∈ l, FIND y, p x y) ⟶ₑ
      FIND ys, List.Forall₂ p l ys) := by
  eff_intro α β _ _ p l g
  eff_obtain f hf := can_choose_find (Fin l.length) (fun _ => β) (fun i => p (l.get i))
  · eff
  · eff_intro i
    eff_apply g (l.get i) (List.get_mem ..)
    eff
  eff_use List.ofFn f
  · eff
  · rw [List.forall₂_iff_get]
    simp
    exact fun i hi => hf ⟨i,hi⟩

theorem match_of_forall₂ {α : Type u} {β : Type v} {p : α → β → Prop}
    {l : List α} {ys : List β} (h : List.Forall₂ p l ys) :
    (∀ x ∈ l, ∃ y ∈ ys, p x y) ∧ (∀ y ∈ ys, ∃ x ∈ l, p x y) := by
  obtain ⟨len, h⟩ := List.forall₂_iff_get.mp h
  constructor
  · intro x hx
    obtain ⟨⟨i,hi⟩, rfl⟩ := List.mem_iff_get.mp hx
    have hi' : i < ys.length := len ▸ hi
    exact ⟨_, List.get_mem .., h i hi hi'⟩
  · intro y hy
    obtain ⟨⟨i,hi⟩, rfl⟩ := List.mem_iff_get.mp hy
    have hi' : i < l.length := len.symm ▸ hi
    exact ⟨_, List.get_mem .., h i hi' hi⟩

/-- Map with a function only required to be effective on members. -/
theorem can_list_map_on :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      INPUT l : List α, ALL f : α → β,
      (INPUT x, ALL _ : x ∈ l, getE (f x)) ⟶ₑ
      getE (l.map f)) := by
  eff_intro α β _ _ l f g
  eff_apply can_list
  · rw [List.length_map]; eff
  eff_intro i h
  rw [List.getElem_map]
  eff_apply g _ (List.getElem_mem _)
  eff

/-- Obtain any satisfying element from a list. -/
theorem can_find_in_list :
    Can (ALL (α : Type u) [ERep α], INPUT l : List α,
      ALL (p : α → Prop) (_ : ∃ x ∈ l, p x),
      (INPUT x, ALL _ : x ∈ l, getE (p x)) ⟶ₑ
      FIND x, x ∈ l ∧ p x) := by
  classical
  eff_intro α _ l p hex g
  let xs := l.attach.filter fun x => decide (p x.val)
  have ne : xs ≠ [] := by
    obtain ⟨x,hx,h⟩ := hex
    exact List.ne_nil_of_mem (show (⟨x,hx⟩ : {x // x ∈ l}) ∈ xs by simp [xs,h])
  eff_have : getE xs
  · eff_have : getE (fun x : {x // x ∈ l} => p x.val)
    · eff_intro x
      eff_apply g _ x.property
      eff
    unfold xs
    eff
  eff_use (xs.head ne).val
  · eff
  · exact ⟨(xs.head ne).property,
      of_decide_eq_true (List.mem_filter.mp (List.head_mem ne)).2⟩

/-! ### Some syntax -/

@[effect] theorem can_list_singleton :
    Can (ALL (α : Type u) [ERep α],
      getE (fun x : α => ({x} : List α))) := by
  eff_intro α _ x
  eff_change getE [x]
  eff

@[effect] theorem can_list_empty :
    Can (ALL (α : Type u) [ERep α], getE (∅ : List α)) :=
  can_list_nil


@[effect] theorem can_list_pure :
    Can (ALL (α : Type u) [ERep α], getE (@Pure.pure List _ α)) := by
  eff_intro α _ x
  eff_change getE [x]
  eff

@[effect] theorem can_list_bind :
    Can (ALL (α β : Type u) [ERep α] [ERep β],
      getE (@Bind.bind List _ α β)) := by
  eff_intro α β _ _ l f
  eff_change getE (l.flatMap f)
  eff

@[effect] theorem can_list_fmap :
    Can (ALL (α β : Type u) [ERep α] [ERep β],
      getE (@Functor.map List _ α β)) :=
  can_list_map

@[effect] theorem can_list_seq :
    Can (ALL (α β : Type u) [ERep α] [ERep β],
      getE (@Seq.seq List _ α β)) := by
  eff_intro α β _ _ fs xs
  eff_change getE (fs.flatMap fun f => (xs ()).map f)
  eff

/-! ### Operations using equality -/

@[effect] theorem can_list_dedup :
    Can (ALL (α : Type u) [ERep α] [DecidableEq α],
      decEqE α ⟶ₑ getE (@List.dedup α _)) := by
  eff_intro α _ _ _
  eff_list_induction x xs _
  · rw [List.dedup_nil]
    eff
  rw [List.dedup_cons]
  eff

@[effect] theorem can_list_countP :
    Can (ALL (α : Type u) [ERep α], getE (@List.countP α)) := by
  eff_intro α _ p
  eff_list_induction x xs _
  · rw [List.countP_nil]
    eff
  rw [List.countP_cons]
  eff

@[effect] theorem can_list_count :
    Can (ALL (α : Type u) [ERep α] [BEq α],
      getE (fun x y : α => x == y) ⟶ₑ getE (@List.count α _)) := by
  eff_expand List.count
  eff

@[effect] theorem can_list_elem :
    Can (ALL (α : Type u) [ERep α] [BEq α],
      getE (fun x y : α => x == y) ⟶ₑ getE (@List.elem α _)) := by
  eff_intro α _ _ _ x
  eff_list_induction y ys _ <;> rw [List.elem] <;> eff_expand <;> eff

@[effect] theorem can_list_contains :
    Can (ALL (α : Type u) [ERep α] [BEq α],
      getE (fun x y : α => x == y) ⟶ₑ getE (@List.contains α _)) := by
  eff_expand List.contains
  eff

@[effect] theorem can_list_idxOf :
    Can (ALL (α : Type u) [ERep α] [BEq α],
      getE (fun x y : α => x == y) ⟶ₑ getE (@List.idxOf α _)) := by
  eff_expand List.idxOf
  eff

@[effect] theorem can_list_erase :
    Can (ALL (α : Type u) [ERep α] [BEq α],
      getE (fun x y : α => x == y) ⟶ₑ getE (@List.erase α _)) := by
  eff_intro α _ _ _
  eff_list_induction x xs _ <;> eff_intro y <;> rw [List.erase] <;> eff_expand <;> eff

@[effect] theorem can_list_lookup :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β] [BEq α],
      getE (fun x y : α => x == y) ⟶ₑ getE (@List.lookup α β _)) := by
  eff_intro α β _ _ _ _ x
  eff_list_induction y ys _
  · rw [List.lookup]
    eff
  eff_destruct! y with [k v]
  rw [List.lookup]
  eff_expand
  eff

@[effect] theorem can_list_perm :
    Can (ALL (α : Type u) [ERep α],
      decEqE α ⟶ₑ getE (@List.Perm α)) := by
  classical
  eff_intro α _ _ xs ys
  eff_via ∀ x ∈ xs ++ ys, xs.count x = ys.count x
  · eff
  · rw [List.perm_iff_count]
    apply propext
    refine ⟨fun h x => ?_, fun h x _ => h x⟩
    by_cases hx : x ∈ xs ++ ys
    · exact h x hx
    · simp only [List.mem_append, not_or] at hx
      rw [List.count_eq_zero.mpr hx.1, List.count_eq_zero.mpr hx.2]

end OAI.NumberTheory.Transcendence.Effective
