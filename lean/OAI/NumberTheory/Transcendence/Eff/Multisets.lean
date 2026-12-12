module

public import OAI.NumberTheory.Transcendence.Eff.Arithmetic
public import OAI.NumberTheory.Transcendence.Eff.MoreTools
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Data.Multiset.Fold
public import Mathlib.Data.Multiset.Sort

/-!
# Multisets

Effective operations with multisets, represented by arbitrary lists. For
instance one can map, filter, sum, or quantify over a multiset without
requiring decidable element equality.

`eff_destruct` gives a list whose coercion is the multiset. For algorithmic
induction, see `can_multiset_induction`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

/-! ## Presentation -/

@[effect] theorem can_multiset_coe :
    Can (ALL (α : Type u) [ERep α],
      getE (fun l : List α => (l : Multiset α))) := by
  eff_intro' α l
  eff_use l
  · eff
  · rfl

@[effect] theorem splitOn_multiset :
    Can (ALL (α : Type u) [ERep α], INPUT s : Multiset α, ALL A : ETask,
      eCase (INPUT l : List α, ALL _ : s = l, A) ⟶ₑ splitOnE s A) := by
  eff_intro α _ (s,h) A k
  eff_change A
  eff_obtain l hl := h
  eff_apply k l hl.symm
  eff

@[effect] theorem can_enum_multiset :
    Can (ALL (α : Type u) [ERep α],
      enumerate α ⟶ₑ enumerate (Multiset α)) := by
  eff_intro' α
  eff_enum fun l : List α => (l : Multiset α)
  · exact fun s => ⟨s.toList, s.coe_toList⟩
  · eff
  · eff

@[effect] theorem can_multiset_zero :
    Can (ALL (α : Type u) [ERep α], getE (0 : Multiset α)) := by
  eff_intro' α
  eff_change getE (([] : List α) : Multiset α)
  eff

@[effect] theorem can_multiset_cons :
    Can (ALL (α : Type u) [ERep α], getE (@Multiset.cons α)) := by
  eff_intro' α x s
  eff_destruct! s with [l]
  eff_change getE ((x :: l : List α) : Multiset α)
  eff

theorem can_multiset_induction :
    Can (ALL (α : Type u) [ERep α] (A : Multiset α → ETask),
      A 0 ⟶ₑ (INPUT x s, A s ⟶ₑ A (x ::ₘ s)) ⟶ₑ INPUT s, A s) := by
  eff_intro α _ A zero cons s
  eff_destruct! s with [l]
  eff_apply can_list_induction α (fun l => A l) _ -- argument after arrows
  · eff_apply zero
  · eff_intro x xs ih
    eff_change A (x ::ₘ (xs : Multiset α))
    eff_apply cons x xs <;> eff
  · eff

/-- On an algorithm goal binding a multiset input, split into zero and cons cases. -/
macro &"eff_multiset_induction " x:Lean.binderIdent s:Lean.binderIdent ih:Lean.binderIdent : tactic =>
  `(tactic|
    (eff_apply can_multiset_induction
     swap
     eff_intro $x:binderIdent $s:binderIdent $ih:binderIdent
     swap))

/-! ## Operations -/

@[effect] theorem can_multiset_add :
    Can (ALL (α : Type u) [ERep α],
      getE (fun s t : Multiset α => s + t)) := by
  eff_intro' α s t
  eff_destruct! s with [l]
  eff_destruct! t with [r]
  rw [Multiset.coe_add]
  eff

@[effect] theorem can_multiset_singleton :
    Can (ALL (α : Type u) [ERep α],
      getE (fun x : α => ({x} : Multiset α))) := by
  eff_intro' α x
  rw [← Multiset.coe_singleton]
  eff

@[effect] theorem can_multiset_replicate :
    Can (ALL (α : Type u) [ERep α],
      getE (@Multiset.replicate α)) := by
  eff_intro' α n x
  rw [← Multiset.coe_replicate]
  eff

@[effect] theorem can_multiset_card :
    Can (ALL (α : Type u) [ERep α],
      getE (@Multiset.card α)) := by
  eff_intro' α s
  eff_destruct! s with [l]
  rw [Multiset.coe_card]
  eff

@[effect] theorem can_multiset_map :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@Multiset.map α β)) := by
  eff_intro' α β f s
  eff_destruct! s with [l]
  rw [Multiset.map_coe]
  eff

@[effect] theorem can_multiset_filterMap :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@Multiset.filterMap α β)) := by
  eff_intro' α β f s
  eff_destruct! s with [l]
  rw [Multiset.filterMap_coe]
  eff

@[effect] theorem can_multiset_pmap :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β] (p : α → Prop),
      getE (@Multiset.pmap α β p)) := by
  eff_intro' α β p f s h
  eff_destruct! s with [l]
  eff_change getE ((l.pmap f (fun a ha => h a ha) : List β) : Multiset β)
  eff

@[effect] theorem can_multiset_attach :
    Can (ALL (α : Type u) [ERep α],
      getE (@Multiset.attach α)) := by
  eff_intro' α s
  eff_destruct! s with [l]
  rw [Multiset.coe_attach]
  eff (full)

@[effect] theorem can_multiset_filter :
    Can (ALL (α : Type u) [ERep α] (p : α → Prop) [DecidablePred p],
      getE p ⟶ₑ getE (@Multiset.filter α p _)) := by
  eff_intro' α p s
  eff_destruct! s with [l]
  rw [Multiset.filter_coe]
  eff

@[effect] theorem can_multiset_sum :
    Can (ALL (α : Type u) [ERep α] [AddCommMonoid α],
      addOps α ⟶ₑ getE (@Multiset.sum α _)) := by
  eff_intro' α s
  eff_destruct! s with [l]
  rw [Multiset.sum_coe]
  eff

@[effect] theorem can_multiset_prod :
    Can (ALL (α : Type u) [ERep α] [CommMonoid α],
      mulOps α ⟶ₑ getE (@Multiset.prod α _)) := by
  eff_intro' α s
  eff_destruct! s with [l]
  rw [Multiset.prod_coe]
  eff

@[effect] theorem can_multiset_countP :
    Can (ALL (α : Type u) [ERep α] (p : α → Prop) [DecidablePred p],
      getE p ⟶ₑ getE (@Multiset.countP α p _)) := by
  eff_intro' α p s
  eff_destruct! s with [l]
  rw [Multiset.coe_countP]
  eff

@[effect] theorem can_multiset_foldr :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β] (f : α → β → β) [LeftCommutative f],
      getE f ⟶ₑ getE (@Multiset.foldr α β f _)) := by
  eff_intro' α β f b s
  eff_destruct! s with [l]
  rw [Multiset.coe_foldr]
  eff

@[effect] theorem can_multiset_foldl :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β] (f : β → α → β) [RightCommutative f],
      getE f ⟶ₑ getE (@Multiset.foldl α β f _)) := by
  eff_intro' α β f b s
  eff_destruct! s with [l]
  rw [Multiset.coe_foldl]
  eff

@[effect] theorem can_multiset_fold :
    Can (ALL (α : Type u) [ERep α]
      (f : α → α → α) [Std.Commutative f] [Std.Associative f],
      getE f ⟶ₑ getE (@Multiset.fold α f _ _)) := by
  unfold Multiset.fold
  eff

@[effect] theorem can_multiset_sup :
    Can (ALL (α : Type u) [ERep α] [SemilatticeSup α] [OrderBot α],
      getE (fun x y : α => x ⊔ y) ⟶ₑ getE (⊥ : α) ⟶ₑ getE (@Multiset.sup α _ _)) := by
  unfold Multiset.sup
  eff

@[effect] theorem can_multiset_inf :
    Can (ALL (α : Type u) [ERep α] [SemilatticeInf α] [OrderTop α],
      getE (fun x y : α => x ⊓ y) ⟶ₑ getE (⊤ : α) ⟶ₑ getE (@Multiset.inf α _ _)) := by
  unfold Multiset.inf
  eff

@[effect] theorem can_multiset_join :
    Can (ALL (α : Type u) [ERep α],
      getE (@Multiset.join α)) := by
  unfold Multiset.join
  eff

@[effect] theorem can_multiset_bind :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@Multiset.bind α β)) := by
  unfold Multiset.bind
  eff

@[effect] theorem can_multiset_product :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@Multiset.product α β)) := by
  unfold Multiset.product
  eff

@[effect] theorem can_multiset_sigma :
    Can (ALL (α : Type u) [ERep α] (β : α → Type v) [∀ x, ERep (β x)],
      getE (@Multiset.sigma α β)) := by
  unfold Multiset.sigma
  eff

@[effect] theorem can_multiset_powerset :
    Can (ALL (α : Type u) [ERep α], getE (@Multiset.powerset α)) := by
  eff_intro' α
  eff_multiset_induction x s _
  · rw [Multiset.powerset_zero]
    eff
  · rw [Multiset.powerset_cons]
    eff

@[effect] theorem can_multiset_powersetCard :
    Can (ALL (α : Type u) [ERep α], getE (@Multiset.powersetCard α)) := by
  eff_intro' α
  eff_apply can_nat_induction (fun n => getE (@Multiset.powersetCard α n))
  · eff_intro s
    rw [Multiset.powersetCard_zero_left]
    eff
  eff_intro n _
  eff_multiset_induction x s _
  · rw [Multiset.powersetCard_zero_right]
    eff
  · rw [Multiset.powersetCard_cons]
    eff

@[effect] theorem can_multiset_pi_empty :
    Can (ALL (α : Type u) (β : α → Type v) [ERep α] [∀ x, ERep (β x)],
      getE (Multiset.Pi.empty β)) := by
  eff_intro' α β x hx
  eff_abort
  simp at hx

@[effect] theorem can_multiset_pi_cons :
    Can (ALL (α : Type u) (β : α → Type v) [ERep α] [∀ x, ERep (β x)] [DecidableEq α]
      (s : Multiset α),
      decEqE α ⟶ₑ getE (@Multiset.Pi.cons α _ β s)) := by
  unfold Multiset.Pi.cons
  eff

@[effect] theorem can_multiset_pi :
    Can (ALL (α : Type u) (β : α → Type v) [ERep α] [∀ x, ERep (β x)] [DecidableEq α],
      decEqE α ⟶ₑ getE (@Multiset.pi α _ β)) := by
  eff_intro' α β
  eff_multiset_induction x s _ <;> eff_intro t
  · rw [Multiset.pi_zero]
    eff
  · rw [Multiset.pi_cons]
    eff

theorem can_multiset_map_on :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      INPUT s : Multiset α, ALL f : α → β,
      (INPUT x, ALL _ : x ∈ s, getE (f x)) ⟶ₑ
      getE (s.map f)) := by
  eff_intro' α β s f +g
  eff_destruct! s with [l]
  rw [Multiset.map_coe]
  eff_apply can_multiset_coe
  eff_apply can_list_map_on
  · eff
  · eff_apply g

/-! ## Bounded quantification -/

@[effect 1100] theorem can_listAll_mem_list :
    Can (ALL (α : Type u) [ERep α], INPUT l : List α,
      listAll {x // x ∈ l}) := by
  eff_intro' α l
  eff_use l.attach
  · eff
  · simp

@[effect 1100] theorem can_listAll_mem_multiset :
    Can (ALL (α : Type u) [ERep α], INPUT s : Multiset α,
      listAll {x // x ∈ s}) := by
  eff_intro' α s
  eff_destruct! s with [l]
  eff_apply can_listAll_mem_list α l
  eff

@[effect] theorem can_multiset_forall :
    Can (ALL (α : Type u) [ERep α], INPUT s : Multiset α,
      ALL p : ∀ x, x ∈ s → Prop,
      (INPUT x, ALL h : x ∈ s, getE (p x h)) ⟶ₑ
      getE (∀ x h, p x h)) := by
  eff_intro' α s
  eff_destruct! s with [l]
  eff_intro p g
  eff_apply can_list_forall α l p
  · eff
  · eff_intro x h
    eff_apply g x h
    eff

@[effect] theorem can_multiset_exists_proof :
    Can (ALL (α : Type u) [ERep α], INPUT s : Multiset α,
      ALL p : ∀ x, x ∈ s → Prop,
      (INPUT x, ALL h : x ∈ s, getE (p x h)) ⟶ₑ
      getE (∃ x h, p x h)) := by
  eff_intro' α s
  eff_destruct! s with [l]
  eff_intro p g
  eff_apply can_list_exists_proof α l p
  · eff
  · eff_intro x h
    eff_apply g x h
    eff

@[effect] theorem can_multiset_exists :
    Can (ALL (α : Type u) [ERep α], INPUT s : Multiset α,
      ALL p : α → Prop,
      (INPUT x, ALL _ : x ∈ s, getE (p x)) ⟶ₑ
      getE (∃ x ∈ s, p x)) := by
  eff_intro' α s
  eff_destruct! s with [l]
  eff_apply can_list_exists α l eff_arrow eff_stop
  eff

@[effect] theorem can_semi_multiset_forall :
    Can (ALL (α : Type u) [ERep α], INPUT s : Multiset α,
      ALL p : ∀ x, x ∈ s → Prop,
      (INPUT x, ALL h : x ∈ s, semi (p x h)) ⟶ₑ
      semi (∀ x h, p x h)) := by
  eff_intro' α s
  eff_destruct! s with [l]
  eff_apply can_semi_list_forall α l eff_arrow eff_stop
  eff

@[effect] theorem can_semi_multiset_exists_proof :
    Can (ALL (α : Type u) [ERep α], INPUT s : Multiset α,
      ALL p : ∀ x, x ∈ s → Prop,
      (INPUT x, ALL h : x ∈ s, semi (p x h)) ⟶ₑ
      semi (∃ x h, p x h)) := by
  eff_intro' α s
  eff_destruct! s with [l]
  eff_apply can_semi_list_exists_proof α l eff_arrow eff_stop
  eff

@[effect] theorem can_semi_multiset_exists :
    Can (ALL (α : Type u) [ERep α], INPUT s : Multiset α,
      ALL p : α → Prop,
      (INPUT x, ALL _ : x ∈ s, semi (p x)) ⟶ₑ
      semi (∃ x ∈ s, p x)) := by
  eff_intro' α s
  eff_destruct! s with [l]
  eff_apply can_semi_list_exists α l eff_arrow eff_stop
  eff

/-! ## Equality and submultisets -/

@[effect] theorem can_list_permutations'Aux :
    Can (ALL (α : Type u) [ERep α],
      getE (@List.permutations'Aux α)) := by
  eff_intro α _ t
  eff_list_induction x xs _ <;> rw [List.permutations'Aux] <;> eff

@[effect] theorem can_list_permutations' :
    Can (ALL (α : Type u) [ERep α],
      getE (@List.permutations' α)) := by
  eff_intro α _
  eff_list_induction x xs _ <;> rw [List.permutations'] <;> eff

@[effect] theorem can_semi_list_perm :
    Can (ALL (α : Type u) [ERep α],
      semiEqE α ⟶ₑ getE (fun l r : List α => semi (l.Perm r))) := by
  eff_intro' α l r
  rw [← List.mem_permutations']
  eff

@[effect] theorem can_multiset_eq :
    Can (ALL (α : Type u) [ERep α],
      decEqE α ⟶ₑ decEqE (Multiset α)) := by
  eff_intro' α s t
  eff_destruct! s with [l]
  eff_destruct! t with [r]
  rw [Multiset.coe_eq_coe]
  eff

@[effect] theorem can_multiset_semi_eq :
    Can (ALL (α : Type u) [ERep α],
      semiEqE α ⟶ₑ semiEqE (Multiset α)) := by
  eff_intro' α s t
  eff_destruct! s with [l]
  eff_destruct! t with [r]
  rw [Multiset.coe_eq_coe]
  eff

@[effect] theorem can_multiset_mem :
    Can (ALL (α : Type u) [ERep α],
      decEqE α ⟶ₑ getE (fun (s : Multiset α) x => x ∈ s)) := by
  eff_intro' α s x
  eff_destruct! s with [l]
  rw [Multiset.mem_coe]
  eff

@[effect] theorem can_multiset_semi_mem :
    Can (ALL (α : Type u) [ERep α],
      semiEqE α ⟶ₑ getE (fun (s : Multiset α) x => semi (x ∈ s))) := by
  eff_intro' α s x
  eff_destruct! s with [l]
  rw [Multiset.mem_coe]
  eff

@[effect] theorem can_multiset_le :
    Can (ALL (α : Type u) [ERep α],
      decEqE α ⟶ₑ decLeE (Multiset α)) := by
  eff_intro' α s t
  rw [← Multiset.mem_powerset]
  eff

@[effect] theorem can_multiset_subset :
    Can (ALL (α : Type u) [ERep α],
      decEqE α ⟶ₑ getE (fun s t : Multiset α => s ⊆ t)) := by
  eff_intro' α s t
  rw [Multiset.subset_iff]
  eff

@[effect] theorem can_multiset_disjoint :
    Can (ALL (α : Type u) [ERep α],
      decEqE α ⟶ₑ getE (fun s t : Multiset α => Disjoint s t)) := by
  eff_intro' α s t
  rw [Multiset.disjoint_left]
  eff

@[effect] theorem can_multiset_semi_le :
    Can (ALL (α : Type u) [ERep α],
      semiEqE α ⟶ₑ getE (fun s t : Multiset α => semi (s ≤ t))) := by
  eff_intro' α s t
  rw [← Multiset.mem_powerset]
  eff

@[effect] theorem can_multiset_semi_subset :
    Can (ALL (α : Type u) [ERep α],
      semiEqE α ⟶ₑ getE (fun s t : Multiset α => semi (s ⊆ t))) := by
  eff_intro' α s t
  rw [Multiset.subset_iff]
  eff

@[effect] theorem can_multiset_semi_lt :
    Can (ALL (α : Type u) [ERep α],
      semiEqE α ⟶ₑ getE (fun s t : Multiset α => semi (s < t))) := by
  eff_intro' α s t
  eff_semi_via s ≤ t ∧ s.card < t.card
  · eff
  · exact ⟨fun ⟨h,k⟩ => h.lt_of_ne (ne_of_apply_ne _ k.ne),
      fun h => ⟨h.le, Multiset.card_lt_card h⟩⟩

@[effect] theorem can_multiset_eq_zero :
    Can (ALL (α : Type u) [ERep α],
      getE (fun s : Multiset α => s = 0)) := by
  eff_intro' α s
  rw [← Multiset.card_eq_zero]
  eff

@[effect] theorem can_multiset_zero_eq :
    Can (ALL (α : Type u) [ERep α],
      getE (fun s : Multiset α => 0 = s)) := by
  eff_intro' α s
  rw [eq_comm]
  eff

/-! ## Operations using decidable equality -/

@[effect] theorem can_list_diff :
    Can (ALL (α : Type u) [ERep α] [BEq α],
      getE (fun x y : α => x == y) ⟶ₑ getE (@List.diff α _)) := by
  eff_intro' α
  eff_have h : getE (fun r l : List α => l.diff r)
  · eff_list_induction x xs _ <;> eff_intro l <;> rw [List.diff] <;> eff
  eff_intro l r
  eff_apply h r l <;> eff

@[effect] theorem can_list_insert :
    Can (ALL (α : Type u) [ERep α] [BEq α],
      getE (fun x y : α => x == y) ⟶ₑ getE (@List.insert α _)) := by
  unfold List.insert
  eff

@[effect] theorem can_list_union :
    Can (ALL (α : Type u) [ERep α] [BEq α],
      getE (fun x y : α => x == y) ⟶ₑ getE (@List.union α _)) := by
  unfold List.union
  eff

@[effect] theorem can_list_inter :
    Can (ALL (α : Type u) [ERep α] [BEq α],
      getE (fun x y : α => x == y) ⟶ₑ getE (@List.inter α _)) := by
  unfold List.inter
  eff

@[effect] theorem can_list_insert_notation :
    Can (ALL (α : Type u) [ERep α] [DecidableEq α],
      decEqE α ⟶ₑ getE (fun (x : α) (l : List α) => insert x l)) := by
  eff_intro' α
  eff_apply can_list_insert α
  eff

@[effect] theorem can_list_union_notation :
    Can (ALL (α : Type u) [ERep α] [BEq α],
      getE (fun x y : α => x == y) ⟶ₑ getE (fun l r : List α => l ∪ r)) := by
  exact can_list_union

@[effect] theorem can_list_inter_notation :
    Can (ALL (α : Type u) [ERep α] [BEq α],
      getE (fun x y : α => x == y) ⟶ₑ getE (fun l r : List α => l ∩ r)) := by
  exact can_list_inter

@[effect] theorem can_multiset_nodup :
    Can (ALL (α : Type u) [ERep α],
      decEqE α ⟶ₑ getE (@Multiset.Nodup α)) := by
  eff_intro' α s
  eff_destruct! s with [l]
  rw [Multiset.coe_nodup]
  eff

@[effect] theorem can_multiset_count :
    Can (ALL (α : Type u) [ERep α] [DecidableEq α],
      decEqE α ⟶ₑ getE (@Multiset.count α _)) := by
  eff_intro' α x s
  eff_destruct! s with [l]
  rw [Multiset.coe_count]
  eff

@[effect] theorem can_multiset_dedup :
    Can (ALL (α : Type u) [ERep α] [DecidableEq α],
      decEqE α ⟶ₑ getE (@Multiset.dedup α _)) := by
  eff_intro' α s
  eff_destruct! s with [l]
  rw [Multiset.coe_dedup]
  eff

@[effect] theorem can_multiset_erase :
    Can (ALL (α : Type u) [ERep α] [DecidableEq α],
      decEqE α ⟶ₑ getE (@Multiset.erase α _)) := by
  eff_intro' α s x
  eff_destruct! s with [l]
  rw [Multiset.coe_erase]
  eff

@[effect] theorem can_multiset_sub :
    Can (ALL (α : Type u) [ERep α] [DecidableEq α],
      decEqE α ⟶ₑ getE (fun s t : Multiset α => s - t)) := by
  eff_intro' α s t
  eff_destruct! s with [l]
  eff_destruct! t with [r]
  rw [Multiset.coe_sub]
  eff

@[effect] theorem can_multiset_ndinsert :
    Can (ALL (α : Type u) [ERep α] [DecidableEq α],
      decEqE α ⟶ₑ getE (@Multiset.ndinsert α _)) := by
  eff_intro' α x s
  eff_destruct! s with [l]
  rw [Multiset.coe_ndinsert]
  eff

@[effect] theorem can_multiset_ndunion :
    Can (ALL (α : Type u) [ERep α] [DecidableEq α],
      decEqE α ⟶ₑ getE (@Multiset.ndunion α _)) := by
  eff_intro' α s t
  eff_destruct! s with [l]
  eff_destruct! t with [r]
  rw [Multiset.coe_ndunion]
  eff

@[effect] theorem can_multiset_ndinter :
    Can (ALL (α : Type u) [ERep α] [DecidableEq α],
      decEqE α ⟶ₑ getE (@Multiset.ndinter α _)) := by
  unfold Multiset.ndinter
  eff

@[effect] theorem can_multiset_union :
    Can (ALL (α : Type u) [ERep α] [DecidableEq α],
      decEqE α ⟶ₑ getE (fun s t : Multiset α => s ∪ t)) := by
  eff_intro' α s t
  rw [Multiset.union_def]
  eff

@[effect] theorem can_multiset_inter :
    Can (ALL (α : Type u) [ERep α] [DecidableEq α],
      decEqE α ⟶ₑ getE (fun s t : Multiset α => s ∩ t)) := by
  eff_intro' α s t
  have h : s ∩ t = s - (s - t) :=
    Multiset.eq_sub_of_add_eq ((add_comm ..).trans (Multiset.sub_add_inter s t))
  rw [h]
  eff

@[effect] theorem can_multiset_sup_pair :
    Can (ALL (α : Type u) [ERep α] [DecidableEq α],
      decEqE α ⟶ₑ getE (fun s t : Multiset α => s ⊔ t)) := by
  eff_intro' α s t
  eff_change getE (s ∪ t)
  eff

@[effect] theorem can_multiset_inf_pair :
    Can (ALL (α : Type u) [ERep α] [DecidableEq α],
      decEqE α ⟶ₑ getE (fun s t : Multiset α => s ⊓ t)) := by
  eff_intro' α s t
  eff_change getE (s ∩ t)
  eff

/-! ## Sorting -/

@[effect] theorem can_list_orderedInsert :
    Can (ALL (α : Type u) [ERep α] (r : α → α → Prop) [DecidableRel r],
      getE r ⟶ₑ getE (List.orderedInsert r)) := by
  eff_intro' α r a
  eff_list_induction b l _
  · rw [List.orderedInsert_nil]
    eff
  · rw [List.orderedInsert_cons]
    eff

@[effect] theorem can_list_insertionSort :
    Can (ALL (α : Type u) [ERep α] (r : α → α → Prop) [DecidableRel r],
      getE r ⟶ₑ getE (List.insertionSort r)) := by
  eff_intro' α r
  eff_list_induction b l _
  · rw [List.insertionSort_nil]
    eff
  · rw [List.insertionSort_cons]
    eff

@[effect] theorem can_multiset_sort :
    Can (ALL (α : Type u) [ERep α] (r : α → α → Prop) [DecidableRel r]
      [IsTrans α r] [Std.Antisymm r] [Std.Total r],
      getE r ⟶ₑ getE (fun s : Multiset α => s.sort r)) := by
  eff_intro' α r s
  eff_destruct! s with [l]
  rw [Multiset.coe_sort, List.mergeSort_eq_insertionSort]
  eff

@[effect] theorem eff_multiset_range : Eff Multiset.range := by
  unfold Multiset.range
  eff

example : Eff (fun s : Multiset ℤ => (s.sort).sum) := by eff

example :
    Can (ALL (α : Type u) [ERep α], INPUT s : Multiset α,
      ALL p : α → Prop, getE p ⟶ₑ
      getE (∀ x ∈ s, p x) ∧ₑ semi (∃ x ∈ s, p x)) := by
  eff

end OAI.NumberTheory.Transcendence.Effective
