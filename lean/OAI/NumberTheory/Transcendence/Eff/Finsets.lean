module

public import OAI.NumberTheory.Transcendence.Eff.Multisets
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Finite sets, big operators

`Finset`s are given by their elements, in arbitrary order, without
repetitions. Effective operations include finite sums and products, and
quantification over a Finset. The automation rules typically ask to compute
the whole function in a higher-order operation (e.g. to take the sum
of `f` over `s`); see `can_finset_sum_on` for just computing it on the set.

`Finset.univ` can be computed given `finData`. Enumeration of Finsets over
an enumerated type here requires decidable equality.

Also basic rules for embeddings (represented by the forward map).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

/-! ## Embeddings -/

instance repEmbedding {α : Type u} {β : Type v} [ERep α] [ERep β] :
    ERep (α ↪ β) :=
  .via fun f => ⇑f

@[effect] theorem can_embedding_mk :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@Function.Embedding.mk α β)) := by
  eff_intro' α β (f,h) _
  eff_apply h

@[effect low] theorem can_embedding_coe :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (fun f : α ↪ β => ⇑f)) := by
  eff_intro' α β (f,h)
  eff_apply h

@[effect] theorem can_embedding_toFun :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@Function.Embedding.toFun α β)) := by
  eff_intro' α β (f,h)
  eff_apply h

universe z

@[effect] theorem can_embedding_refl :
    Can (ALL (α : Type u) [ERep α],
      getE (@Function.Embedding.refl α)) := by
  unfold Function.Embedding.refl
  eff

@[effect] theorem can_embedding_trans :
    Can (ALL (α : Type u) (β : Type v) (γ : Type w) [ERep α] [ERep β] [ERep γ],
      getE (@Function.Embedding.trans α β γ)) := by
  unfold Function.Embedding.trans
  eff

@[effect] theorem can_embedding_subtype :
    Can (ALL (α : Type u) [ERep α] (p : α → Prop),
      getE (@Function.Embedding.subtype α p)) := by
  unfold Function.Embedding.subtype
  eff

@[effect] theorem can_embedding_inl :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@Function.Embedding.inl α β)) := by
  unfold Function.Embedding.inl
  eff

@[effect] theorem can_embedding_inr :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@Function.Embedding.inr α β)) := by
  unfold Function.Embedding.inr
  eff

@[effect] theorem can_embedding_prodMap :
    Can (ALL (α : Type u) (β : Type v) (γ : Type w) (δ : Type z) [ERep α] [ERep β] [ERep γ] [ERep δ],
      getE (@Function.Embedding.prodMap α β γ δ)) := by
  unfold Function.Embedding.prodMap
  eff

@[effect] theorem can_embedding_sumMap :
    Can (ALL (α : Type u) (β : Type v) (γ : Type w) (δ : Type z) [ERep α] [ERep β] [ERep γ] [ERep δ],
      getE (@Function.Embedding.sumMap α β γ δ)) := by
  unfold Function.Embedding.sumMap
  eff

@[effect] theorem can_embedding_sigmaMk :
    Can (ALL (α : Type u) [ERep α] (β : α → Type v) [∀ x, ERep (β x)],
      getE (@Function.Embedding.sigmaMk α β)) := by
  unfold Function.Embedding.sigmaMk
  eff

@[effect] theorem can_equiv_toEmbedding :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@Equiv.toEmbedding α β)) := by
  unfold Equiv.toEmbedding
  eff

@[effect] theorem can_embedding_decEqE :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      listAll α ⟶ₑ decEqE β ⟶ₑ decEqE (α ↪ β)) := by
  eff_intro' α β x y
  rw [DFunLike.ext_iff]
  eff

@[effect] theorem can_embedding_semiEqE :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      listAll α ⟶ₑ semiEqE β ⟶ₑ semiEqE (α ↪ β)) := by
  eff_intro' α β x y
  rw [DFunLike.ext_iff]
  eff

@[effect] theorem can_embedding_listAll :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      finData α ⟶ₑ decEqE β ⟶ₑ listAll β ⟶ₑ listAll (α ↪ β)) := by
  eff_intro' α β
  eff_apply can_listAll_surj {f : α → β // Function.Injective f} (α ↪ β)
    (fun f => ⟨f.val, f.property⟩)
    (fun f => ⟨⟨f, f.injective⟩, rfl⟩) <;> eff

@[effect] theorem can_embedding_enumerate :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      finData α ⟶ₑ decEqE β ⟶ₑ enumerate β ⟶ₑ enumerate (α ↪ β)) := by
  eff_intro' α β
  eff_apply can_enum_surj {f : α → β // Function.Injective f} (α ↪ β)
    (fun f => ⟨f.val, f.property⟩)
    (fun f => ⟨⟨f, f.injective⟩, rfl⟩) <;> eff

/-! ## Constructors and basic operations -/

@[effect] theorem can_finset_mk :
    Can (ALL (α : Type u) [ERep α],
      getE (@Finset.mk α)) := by
  eff_intro' α (s,h) _
  eff_apply h

@[effect] theorem can_finset_val :
    Can (ALL (α : Type u) [ERep α],
      getE (@Finset.val α)) := by
  eff_intro' α (s,h)
  eff_apply h

@[effect] theorem can_multiset_toFinset :
    Can (ALL (α : Type u) [ERep α] [DecidableEq α],
      decEqE α ⟶ₑ getE (@Multiset.toFinset α _)) := by
  unfold Multiset.toFinset
  eff

@[effect] theorem can_list_toFinset :
    Can (ALL (α : Type u) [ERep α] [DecidableEq α],
      decEqE α ⟶ₑ getE (@List.toFinset α _)) := by
  unfold List.toFinset
  eff

@[effect] theorem eff_finset_range : Eff Finset.range := by
  unfold Finset.range
  eff

@[effect] theorem can_finset_empty :
    Can (ALL (α : Type u) [ERep α],
      getE (@Finset.empty α)) := by
  unfold Finset.empty
  eff

@[effect] theorem can_finset_cons :
    Can (ALL (α : Type u) [ERep α],
      getE (@Finset.cons α)) := by
  unfold Finset.cons
  eff

@[effect] theorem can_finset_card :
    Can (ALL (α : Type u) [ERep α],
      getE (@Finset.card α)) := by
  unfold Finset.card
  eff

@[effect] theorem can_finset_erase :
    Can (ALL (α : Type u) [ERep α] [DecidableEq α],
      decEqE α ⟶ₑ getE (@Finset.erase α _)) := by
  unfold Finset.erase
  eff

@[effect] theorem can_finset_map :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@Finset.map α β)) := by
  unfold Finset.map
  eff

@[effect] theorem can_finset_image :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β] [DecidableEq β],
      decEqE β ⟶ₑ getE (@Finset.image α β _)) := by
  unfold Finset.image
  eff

@[effect] theorem can_finset_filter :
    Can (ALL (α : Type u) [ERep α] (p : α → Prop) [DecidablePred p],
      getE p ⟶ₑ getE (@Finset.filter α p _)) := by
  unfold Finset.filter
  eff

@[effect] theorem can_finset_attach :
    Can (ALL (α : Type u) [ERep α],
      getE (@Finset.attach α)) := by
  unfold Finset.attach
  eff (full)

@[effect] theorem can_finset_subtype :
    Can (ALL (α : Type u) [ERep α] (p : α → Prop) [DecidablePred p],
      getE p ⟶ₑ getE (@Finset.subtype α p _)) := by
  unfold Finset.subtype
  eff

@[effect] theorem can_finset_disjUnion :
    Can (ALL (α : Type u) [ERep α],
      getE (@Finset.disjUnion α)) := by
  unfold Finset.disjUnion
  eff

@[effect] theorem can_finset_empty_notation :
    Can (ALL (α : Type u) [ERep α],
      getE (∅ : Finset α)) := by
  exact can_finset_empty

@[effect] theorem can_finset_bot :
    Can (ALL (α : Type u) [ERep α],
      getE (⊥ : Finset α)) := by
  exact can_finset_empty

@[effect] theorem can_finset_singleton :
    Can (ALL (α : Type u) [ERep α],
      getE (fun x : α => ({x} : Finset α))) := by
  eff_intro' α x
  eff_rep
  rw [Finset.singleton_val]
  eff

@[effect] theorem can_finset_insert :
    Can (ALL (α : Type u) [ERep α] [DecidableEq α],
      decEqE α ⟶ₑ getE (fun (x : α) (s : Finset α) => insert x s)) := by
  eff_intro' α x s
  eff_rep
  rw [Finset.insert_val]
  eff

@[effect] theorem can_finset_union :
    Can (ALL (α : Type u) [ERep α] [DecidableEq α],
      decEqE α ⟶ₑ getE (fun s t : Finset α => s ∪ t)) := by
  eff_intro' α s t
  eff_rep
  rw [Finset.union_val]
  eff

@[effect] theorem can_finset_inter :
    Can (ALL (α : Type u) [ERep α] [DecidableEq α],
      decEqE α ⟶ₑ getE (fun s t : Finset α => s ∩ t)) := by
  eff_intro' α s t
  eff_rep
  rw [Finset.inter_val]
  eff

@[effect] theorem can_finset_sdiff :
    Can (ALL (α : Type u) [ERep α] [DecidableEq α],
      decEqE α ⟶ₑ getE (fun s t : Finset α => s \ t)) := by
  eff_intro' α s t
  eff_rep
  rw [Finset.sdiff_val]
  eff

@[effect] theorem can_finset_sup_pair :
    Can (ALL (α : Type u) [ERep α] [DecidableEq α],
      decEqE α ⟶ₑ getE (fun s t : Finset α => s ⊔ t)) := by
  exact can_finset_union

@[effect] theorem can_finset_inf_pair :
    Can (ALL (α : Type u) [ERep α] [DecidableEq α],
      decEqE α ⟶ₑ getE (fun s t : Finset α => s ⊓ t)) := by
  exact can_finset_inter

/-! ## Induction -/

@[effect] theorem splitOn_finset :
    Can (ALL (α : Type u) [ERep α], INPUT s : Finset α, ALL A : ETask,
      eCase (ALL _ : s = ∅, A) ⟶ₑ
      eCase (INPUT x t, ALL (h : x ∉ t) (_ : s = Finset.cons x t h), A) ⟶ₑ
      splitOnE s A) := by
  eff_intro α _ (s,alg) A empty cons
  eff_change A
  eff_obtain l hl := alg
  eff_destruct! l with [] [x l]
  · eff_apply empty (Finset.val_injective hl.symm)
  · have h := s.nodup
    rw [← hl, Multiset.coe_nodup, List.nodup_cons] at h
    eff_apply cons x ⟨l, Multiset.coe_nodup.mpr h.2⟩ h.1 (Finset.val_injective hl.symm) <;> eff

theorem can_finset_induction :
    Can (ALL (α : Type u) [ERep α] (A : Finset α → ETask),
      A ∅ ⟶ₑ
      (INPUT x s, ALL h, A s ⟶ₑ A (Finset.cons x s h)) ⟶ₑ
      INPUT s, A s) := by
  eff_intro α _ A empty cons
  eff_rec ih on s => s.card
  eff_destruct! s with [] [x t h]
  · eff_apply empty
  eff_apply cons x t h
  · eff
  · eff
  eff_apply ih t (by simp)
  eff

/-- On a goal binding a finset input, split into empty and cons cases. -/
macro &"eff_finset_induction " x:Lean.binderIdent s:Lean.binderIdent
    h:Lean.binderIdent ih:Lean.binderIdent : tactic =>
  `(tactic|
    (eff_apply can_finset_induction
     swap
     eff_intro $x:binderIdent $s:binderIdent $h:binderIdent $ih:binderIdent
     swap))

/-! ## Bounded quantification -/

@[effect 1100] theorem can_listAll_mem_finset :
    Can (ALL (α : Type u) [ERep α], INPUT s : Finset α,
      listAll {x // x ∈ s}) := by
  eff_intro' α s
  eff_apply can_listAll_mem_multiset α s.val
  eff

@[effect] theorem can_finset_forall :
    Can (ALL (α : Type u) [ERep α], INPUT s : Finset α,
      ALL p : ∀ x, x ∈ s → Prop,
      (INPUT x, ALL h : x ∈ s, getE (p x h)) ⟶ₑ
      getE (∀ x h, p x h)) := by
  eff_intro' α s
  eff_apply can_multiset_forall α s.val eff_arrow eff_stop
  eff

@[effect] theorem can_finset_exists_proof :
    Can (ALL (α : Type u) [ERep α], INPUT s : Finset α,
      ALL p : ∀ x, x ∈ s → Prop,
      (INPUT x, ALL h : x ∈ s, getE (p x h)) ⟶ₑ
      getE (∃ x h, p x h)) := by
  eff_intro' α s
  eff_apply can_multiset_exists_proof α s.val eff_arrow eff_stop
  eff

@[effect] theorem can_finset_exists :
    Can (ALL (α : Type u) [ERep α], INPUT s : Finset α,
      ALL p : α → Prop,
      (INPUT x, ALL _ : x ∈ s, getE (p x)) ⟶ₑ
      getE (∃ x ∈ s, p x)) := by
  eff_intro' α s
  eff_apply can_multiset_exists α s.val eff_arrow eff_stop
  eff

@[effect] theorem can_semi_finset_forall :
    Can (ALL (α : Type u) [ERep α], INPUT s : Finset α,
      ALL p : ∀ x, x ∈ s → Prop,
      (INPUT x, ALL h : x ∈ s, semi (p x h)) ⟶ₑ
      semi (∀ x h, p x h)) := by
  eff_intro' α s
  eff_apply can_semi_multiset_forall α s.val eff_arrow eff_stop
  eff

@[effect] theorem can_semi_finset_exists_proof :
    Can (ALL (α : Type u) [ERep α], INPUT s : Finset α,
      ALL p : ∀ x, x ∈ s → Prop,
      (INPUT x, ALL h : x ∈ s, semi (p x h)) ⟶ₑ
      semi (∃ x h, p x h)) := by
  eff_intro' α s
  eff_apply can_semi_multiset_exists_proof α s.val eff_arrow eff_stop
  eff

@[effect] theorem can_semi_finset_exists :
    Can (ALL (α : Type u) [ERep α], INPUT s : Finset α,
      ALL p : α → Prop,
      (INPUT x, ALL _ : x ∈ s, semi (p x)) ⟶ₑ
      semi (∃ x ∈ s, p x)) := by
  eff_intro' α s
  eff_apply can_semi_multiset_exists α s.val eff_arrow eff_stop
  eff

/-! ## Membership, equality and inclusion -/

@[effect] theorem can_finset_eq_empty :
    Can (ALL (α : Type u) [ERep α],
      getE (fun s : Finset α => s = ∅)) := by
  eff_intro' α s
  rw [← Finset.card_eq_zero]
  eff

@[effect] theorem can_finset_empty_eq :
    Can (ALL (α : Type u) [ERep α],
      getE (fun s : Finset α => ∅ = s)) := by
  eff_intro' α s
  rw [eq_comm]
  eff

@[effect] theorem can_finset_Nonempty :
    Can (ALL (α : Type u) [ERep α],
      getE (@Finset.Nonempty α)) := by
  eff_intro' α s
  rw [← Finset.card_pos]
  eff

@[effect] theorem can_finset_mem :
    Can (ALL (α : Type u) [ERep α],
      decEqE α ⟶ₑ getE (fun (s : Finset α) x => x ∈ s)) := by
  eff_intro' α s x
  rw [← Finset.mem_val]
  eff

@[effect] theorem can_finset_mem_coe :
    Can (ALL (α : Type u) [ERep α],
      decEqE α ⟶ₑ getE (fun (s : Finset α) x => x ∈ (s : Set α))) := by
  eff_intro' α s x
  rw [Finset.mem_coe]
  eff

@[effect] theorem can_finset_eq :
    Can (ALL (α : Type u) [ERep α],
      decEqE α ⟶ₑ decEqE (Finset α)) := by
  eff_intro' α s t
  rw [← Finset.val_inj]
  eff

@[effect] theorem can_finset_le :
    Can (ALL (α : Type u) [ERep α],
      decEqE α ⟶ₑ decLeE (Finset α)) := by
  eff_intro' α s t
  rw [← Finset.val_le_iff]
  eff

@[effect] theorem can_finset_disjoint :
    Can (ALL (α : Type u) [ERep α],
      decEqE α ⟶ₑ getE (fun s t : Finset α => Disjoint s t)) := by
  eff_intro' α s t
  rw [Finset.disjoint_left]
  eff

@[effect] theorem can_finset_semi_mem :
    Can (ALL (α : Type u) [ERep α],
      semiEqE α ⟶ₑ getE (fun (s : Finset α) x => semi (x ∈ s))) := by
  eff_intro' α s x
  rw [← Finset.mem_val]
  eff

@[effect] theorem can_finset_semi_mem_coe :
    Can (ALL (α : Type u) [ERep α],
      semiEqE α ⟶ₑ getE (fun (s : Finset α) x => semi (x ∈ (s : Set α)))) := by
  eff_intro' α s x
  rw [Finset.mem_coe]
  eff

@[effect] theorem can_finset_semi_eq :
    Can (ALL (α : Type u) [ERep α],
      semiEqE α ⟶ₑ semiEqE (Finset α)) := by
  eff_intro' α s t
  rw [← Finset.val_inj]
  eff

@[effect] theorem can_finset_semi_le :
    Can (ALL (α : Type u) [ERep α],
      semiEqE α ⟶ₑ getE (fun s t : Finset α => semi (s ⊆ t))) := by
  eff_intro' α s t
  rw [← Finset.val_le_iff]
  eff

@[effect] theorem can_finset_semi_lt :
    Can (ALL (α : Type u) [ERep α],
      semiEqE α ⟶ₑ getE (fun s t : Finset α => semi (s ⊂ t))) := by
  eff_intro' α s t
  rw [← Finset.val_lt_iff]
  eff

/-! ## Big operators and other constructions -/

@[effect] theorem can_finset_fold :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β]
      (op : β → β → β) [Std.Commutative op] [Std.Associative op],
      getE op ⟶ₑ getE (@Finset.fold α β op _ _)) := by
  unfold Finset.fold
  eff

@[effect] theorem can_finset_sum :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β] [AddCommMonoid β],
      addOps β ⟶ₑ getE (@Finset.sum α β _)) := by
  unfold Finset.sum
  eff

@[effect] theorem can_finset_prod :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β] [CommMonoid β],
      mulOps β ⟶ₑ getE (@Finset.prod α β _)) := by
  unfold Finset.prod
  eff

@[effect] theorem can_finset_sup :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β] [SemilatticeSup α] [OrderBot α],
      getE (fun x y : α => x ⊔ y) ⟶ₑ getE (⊥ : α) ⟶ₑ getE (@Finset.sup α β _ _)) := by
  unfold Finset.sup
  eff

@[effect] theorem can_finset_inf :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β] [SemilatticeInf α] [OrderTop α],
      getE (fun x y : α => x ⊓ y) ⟶ₑ getE (⊤ : α) ⟶ₑ getE (@Finset.inf α β _ _)) := by
  unfold Finset.inf
  eff

@[effect] theorem can_finset_biUnion :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β] [DecidableEq β],
      decEqE β ⟶ₑ getE (@Finset.biUnion α β _)) := by
  unfold Finset.biUnion
  eff

@[effect] theorem can_finset_disjiUnion :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@Finset.disjiUnion α β)) := by
  unfold Finset.disjiUnion
  eff

@[effect] theorem can_finset_powerset :
    Can (ALL (α : Type u) [ERep α],
      getE (@Finset.powerset α)) := by
  unfold Finset.powerset
  eff

@[effect] theorem can_finset_powersetCard :
    Can (ALL (α : Type u) [ERep α],
      getE (@Finset.powersetCard α)) := by
  unfold Finset.powersetCard
  eff

@[effect] theorem can_finset_sigma :
    Can (ALL (α : Type u) [ERep α] (β : α → Type v) [∀ x, ERep (β x)],
      getE (@Finset.sigma α β)) := by
  unfold Finset.sigma
  eff

@[effect] theorem can_finset_pi :
    Can (ALL (α : Type u) [ERep α] (β : α → Type v) [∀ x, ERep (β x)] [DecidableEq α],
      decEqE α ⟶ₑ getE (@Finset.pi α β _)) := by
  unfold Finset.pi
  eff (full)

@[effect] theorem can_finset_sort :
    Can (ALL (α : Type u) [ERep α] (r : α → α → Prop) [DecidableRel r]
      [IsTrans α r] [Std.Antisymm r] [Std.Total r],
      getE r ⟶ₑ getE (fun s : Finset α => s.sort r)) := by
  unfold Finset.sort
  eff

@[effect] theorem can_list_sprod :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (fun (s : List α) (t : List β) => s ×ˢ t)) := by
  exact can_list_product

@[effect] theorem can_multiset_sprod :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (fun (s : Multiset α) (t : Multiset β) => s ×ˢ t)) := by
  exact can_multiset_product

@[effect] theorem can_multiset_disjSum :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@Multiset.disjSum α β)) := by
  unfold Multiset.disjSum
  eff

@[effect] theorem can_finset_disjSum :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@Finset.disjSum α β)) := by
  unfold Finset.disjSum
  eff

@[effect] theorem can_finset_product :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@Finset.product α β)) := by
  unfold Finset.product
  eff

@[effect] theorem can_finset_sprod :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (fun (s : Finset α) (t : Finset β) => s ×ˢ t)) := by
  exact can_finset_product

@[effect] theorem can_finset_piecewise :
    Can (ALL (α : Type u) [ERep α] (β : α → Type v) [∀ x, ERep (β x)],
      decEqE α ⟶ₑ INPUT (s : Finset α) (f g : ∀ x, β x),
      ALL [∀ x, Decidable (x ∈ s)],
      getE (s.piecewise f g)) := by
  unfold Finset.piecewise
  eff

theorem can_finset_val_map_on :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      INPUT s : Finset α, ALL f : α → β,
      (INPUT x, ALL _ : x ∈ s, getE (f x)) ⟶ₑ
      getE (s.val.map f)) := by
  eff_intro' α β s f +g
  eff_apply can_multiset_map_on
  · eff
  · eff_apply g

theorem can_finset_sum_on :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β] [AddCommMonoid β],
      addOps β ⟶ₑ
      INPUT s : Finset α, ALL f : α → β,
      (INPUT x, ALL _ : x ∈ s, getE (f x)) ⟶ₑ
      getE (s.sum f)) := by
  eff_intro' α β s f +g
  unfold Finset.sum
  eff_apply can_multiset_sum
  · eff
  eff_apply can_finset_val_map_on
  · eff
  · eff_apply g

theorem can_finset_prod_on :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β] [CommMonoid β],
      mulOps β ⟶ₑ
      INPUT s : Finset α, ALL f : α → β,
      (INPUT x, ALL _ : x ∈ s, getE (f x)) ⟶ₑ
      getE (s.prod f)) := by
  eff_intro' α β s f +g
  unfold Finset.prod
  eff_apply can_multiset_prod
  · eff
  eff_apply can_finset_val_map_on
  · eff
  · eff_apply g

theorem can_finset_image_on :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β] [DecidableEq β],
      decEqE β ⟶ₑ INPUT s : Finset α, ALL f : α → β,
      (INPUT x, ALL _ : x ∈ s, getE (f x)) ⟶ₑ
      getE (s.image f)) := by
  eff_intro' α β s f +g
  unfold Finset.image
  eff_apply can_multiset_toFinset
  · eff
  eff_apply can_finset_val_map_on
  · eff
  · eff_apply g

theorem can_finset_filter_on :
    Can (ALL (α : Type u) [ERep α], INPUT s : Finset α,
      ALL (p : α → Prop) [DecidablePred p],
      (INPUT x, ALL _ : x ∈ s, getE (p x)) ⟶ₑ
      getE (s.filter p)) := by
  eff_intro' α s p +g
  eff_have : getE (fun x : s => p x.val)
  · eff_intro x
    eff_apply g x.val x.property
    eff
  eff_via (s.attach.filter (fun x => p x.val)).map (Function.Embedding.subtype _)
  · eff
  · ext; simp; exact and_comm

/-! ## Universes of finite types -/

theorem can_finset_all :
    Can (ALL (α : Type u) [ERep α],
      finData α ⟶ₑ FIND s : Finset α, ∀ x, x ∈ s) := by
  classical
  eff_intro' α +fd
  eff_obtain l hl := fd eff_snd
  eff_use l.toFinset
  · eff
  · simpa

@[effect] theorem can_finset_univ :
    Can (ALL (α : Type u) [ERep α] [Fintype α],
      finData α ⟶ₑ getE (Finset.univ : Finset α)) := by
  eff_intro' α
  eff_obtain s hs := can_finset_all α
  · eff
  eff_via s
  · eff
  · ext; simp [hs]

@[effect 1100] theorem can_finset_univ_mem :
    Can (ALL (α : Type u) [ERep α], INPUT s : Finset α,
      ALL [Fintype s], getE (Finset.univ : Finset s)) := by
  eff_intro' α s
  eff_via s.attach
  · eff
  · ext; simp

theorem can_listAll_of_univ :
    Can (ALL (α : Type u) [ERep α] [Fintype α],
      getE (Finset.univ : Finset α) ⟶ₑ listAll α) := by
  eff_intro' α +u
  eff_obtain l hl := u
  eff_use l
  · eff
  · intro x
    beta_reduce at hl
    rw [← Multiset.mem_coe, hl, Finset.mem_val]
    exact Finset.mem_univ _

@[effect] theorem can_listAll_finset :
    Can (ALL (α : Type u) [ERep α],
      finData α ⟶ₑ listAll (Finset α)) := by
  eff_intro' α
  eff_obtain s hs := can_finset_all α
  · eff
  eff_have h : getE s.powerset
  · eff
  eff_obtain l hl := h
  eff_use l
  · eff
  · intro t
    beta_reduce at hl
    rw [← Multiset.mem_coe, hl, Finset.mem_val, Finset.mem_powerset]
    exact fun a _ => hs a

@[effect] theorem can_enum_finset :
    Can (ALL (α : Type u) [ERep α],
      enumerate α ⟶ₑ decEqE α ⟶ₑ enumerate (Finset α)) := by
  classical
  eff_intro' α
  eff_enum fun l : List α => l.toFinset
  · exact fun s => ⟨s.toList, by simp⟩
  · eff
  · eff

@[effect] theorem can_fintype_piFinset :
    Can (ALL (α : Type u) (β : α → Type v) [ERep α] [∀ a, ERep (β a)]
      [DecidableEq α] [Fintype α],
      finData α ⟶ₑ getE (@Fintype.piFinset α _ _ β)) := by
  unfold Fintype.piFinset
  eff

@[effect] theorem can_finset_top :
    Can (ALL (α : Type u) [ERep α] [Fintype α],
      getE (Finset.univ : Finset α) ⟶ₑ getE (⊤ : Finset α)) := by
  eff_intro' α +h
  eff_apply h

@[effect] theorem can_finset_compl :
    Can (ALL (α : Type u) [ERep α] [Fintype α] [DecidableEq α],
      finData α ⟶ₑ getE (fun s : Finset α => sᶜ)) := by
  eff_intro' α s
  rw [Finset.compl_eq_univ_sdiff]
  eff

@[effect] theorem can_set_toFinset :
    Can (ALL (α : Type u) [ERep α] (s : Set α) [Fintype s],
      getE (Finset.univ : Finset s) ⟶ₑ getE s.toFinset) := by
  unfold Set.toFinset
  eff

@[effect] theorem can_set_finite_toFinset :
    Can (ALL (α : Type u) [ERep α] (s : Set α) (h : s.Finite),
      finData s ⟶ₑ getE h.toFinset) := by
  unfold Set.Finite.toFinset
  eff

/-! ## Choice -/

theorem can_get_mem_finset :
    Can (ALL (α : Type u) [ERep α], INPUT s : Finset α, ALL _ : s.Nonempty,
      FIND x, x ∈ s) := by
  eff_intro' α s h
  eff_destruct! s with [] [x t hx]
  · eff_abort
    simp at h
  eff_use x
  · eff
  · simp

theorem can_find_in_finset :
    Can (ALL (α : Type u) [ERep α], INPUT s : Finset α,
      ALL (p : α → Prop) (_ : ∃ x ∈ s, p x),
      (INPUT x, ALL _ : x ∈ s, semi (p x)) ⟶ₑ
      FIND x, x ∈ s ∧ p x) := by
  eff_intro' α s p h +g
  eff_obtain x hx : FIND x : s, p x.val
  · eff_search
    · simpa using h
    · -- Via listing the members; does not need any information on α.
      eff_apply can_enum_of_list
      eff
    · eff_intro x
      eff_apply g x.val x.property
      eff
  eff_use x.val
  · eff
  · exact ⟨x.property, hx⟩

@[effect] theorem can_finset_choose :
    Can (ALL (α : Type u) [ERep α], INPUT s : Finset α,
      ALL (p : α → Prop) [DecidablePred p] (h : ∃! x, x ∈ s ∧ p x),
      (INPUT x, ALL _ : x ∈ s, semi (p x)) ⟶ₑ
      getE (s.choose p h)) := by
  eff_intro' α s p h +g
  eff_obtain x hx := can_find_in_finset α s p h.exists
  · eff
  · eff_apply g
  eff_via x
  · eff
  · exact h.unique hx (s.choose_spec p h)

@[effect] theorem can_finset_chooseX :
    Can (ALL (α : Type u) [ERep α], INPUT s : Finset α,
      ALL (p : α → Prop) [DecidablePred p] (h : ∃! x, x ∈ s ∧ p x),
      (INPUT x, ALL _ : x ∈ s, semi (p x)) ⟶ₑ
      getE (s.chooseX p h)) := by
  exact can_finset_choose

/-! ## Tests -/

example :
    Can (ALL (α : Type u) [ERep α], INPUT s : Finset α,
      listAll s ∧ₑ getE (Finset.univ : Finset s)) := by
  eff

example :
    Can (ALL (α : Type u) [ERep α], INPUT s : Finset α,
      getE (fun p : α → Prop => ∀ x ∈ (s : Set α), p x)) := by
  eff

example :
    Can (ALL (α : Type u) [ERep α] [Fintype α],
      finData α ⟶ₑ INPUT f : α → α → ℚ,
      getE (∑ i, ∏ j, f i j)) := by
  eff

end OAI.NumberTheory.Transcendence.Effective
