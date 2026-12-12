module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Cases
public import Mathlib.Data.List.Sigma

/-!
# List algorithms

Related to OAI.NumberTheory.Transcendence.Eff.ListOps.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Polytime

universe u v w
variable {s : Shape}

@[pt_rule] theorem list_length :
    CanPT (ALLP (α : Type u) [PRep α], ApplyP (@List.length α)) := by
  pt_intro α _ l
  pt_obtain w hw := asWord (Get l)
  · pt
  pt_via w.len
  · pt
  · exact (packList_len (l := l.map Get) hw).trans (List.length_map ..)

@[pt_rule] theorem list_getElem :
    CanPT (ALLP (α : Type u) [PRep α],
      INPUTP (l : List α) (i : ℕ), ALLP h : i < l.length, Get l[i]) := by
  pt_intro α _ (l,hl) i hi
  pt_have t := packEntryPT (l.map Get) i (by simpa) pt_stop
  · pt_apply hl pt_stop
  · pt
  rw [List.getElem_map] at t
  pt_apply t pt_stop

/-- Tabulate a list given its length and element algorithm. -/
theorem listPT :
    CanPT (ALLP (α : Type u) [PRep α] (l : List α),
      Get l.length ⟶ₚ
      (INPUTP i : ℕ, ALLP h : i < l.length, Get l[i]) ⟶ₚ Get l) := by
  pt_intro α _ l _ _
  pt_rep
  pt_apply tabListPT
  · rw [List.length_map]; pt
  · pt_intro i hi
    rw [List.getElem_map]
    pt

@[pt_rule] theorem list_get :
    CanPT (ALLP (α : Type u) [PRep α], ApplyP₂ (@List.get α)) := by
  pt_intro α _ l i
  rw [List.get_eq_getElem]
  pt

@[pt_rule] theorem list_getElem_fin :
    CanPT (ALLP (α : Type u) [PRep α] (n : ℕ),
      INPUTP (l : List α) (i : Fin n), ALLP h : i.val < l.length, Get l[i]) := by
  pt_intro α _ _ l i h
  pt_change Get l[i.val]
  pt

@[pt_rule] theorem list_getElem? :
    CanPT (ALLP (α : Type u) [PRep α],
      INPUTP (l : List α) (i : ℕ), Get l[i]?) := by
  pt_intro α _ l i
  rw [getElem?_def]
  pt

@[pt_rule] theorem list_getElem?_fin :
    CanPT (ALLP (α : Type u) [PRep α] (n : ℕ),
      INPUTP (l : List α) (i : Fin n), Get l[i]?) := by
  pt_intro α _ _ l i
  pt_change Get l[i.val]?
  pt

@[pt_rule] theorem list_nil :
    CanPT (ALLP (α : Type u) [PRep α], Get ([] : List α)) := by
  pt_intro α _
  pt_change Get PWord.nil
  pt

@[pt_rule] theorem list_cons :
    CanPT (ALLP (α : Type u) [PRep α], ApplyP₂ (@List.cons α)) := by
  pt_intro α _ x l
  pt_change Get x ⋏ₚ Get l
  pt

@[pt_rule] theorem list_append :
    CanPT (ALLP (α : Type u) [PRep α], ApplyP₂ (fun l r : List α => l ++ r)) := by
  pt_intro α _ _ _
  pt_apply listPT
  · rw [List.length_append]; pt
  · pt_intro i hi; rw [List.getElem_append]; pt

@[pt_rule] theorem list_reverse :
    CanPT (ALLP (α : Type u) [PRep α], ApplyP (@List.reverse α)) := by
  pt_intro α _ _
  pt_apply listPT
  · rw [List.length_reverse]; pt
  · pt_intro i hi; rw [List.getElem_reverse]; pt

@[pt_rule] theorem list_drop :
    CanPT (ALLP (α : Type u) [PRep α], ApplyP₂ (@List.drop α)) := by
  pt_intro α _ _ _
  pt_apply listPT
  · rw [List.length_drop]; pt
  · pt_intro i hi; rw [List.getElem_drop]; pt

@[pt_rule] theorem list_take :
    CanPT (ALLP (α : Type u) [PRep α], ApplyP₂ (@List.take α)) := by
  pt_intro α _ _ _
  pt_apply listPT
  · rw [List.length_take]; pt
  · pt_intro i hi; rw [List.getElem_take]; pt

@[pt_rule] theorem list_tail :
    CanPT (ALLP (α : Type u) [PRep α], ApplyP (@List.tail α)) := by
  pt_intro α _ _
  pt_apply listPT
  · rw [List.length_tail]; pt
  · pt_intro i hi; rw [List.getElem_tail]; pt

@[pt_rule] theorem list_dropLast :
    CanPT (ALLP (α : Type u) [PRep α], ApplyP (@List.dropLast α)) := by
  pt_intro α _ _
  pt_apply listPT
  · rw [List.length_dropLast]; pt
  · pt_intro i hi; rw [List.getElem_dropLast]; pt

@[pt_rule] theorem list_replicate :
    CanPT (ALLP (α : Type u) [PRep α], ApplyP₂ (@List.replicate α)) := by
  pt_intro α _ _ _
  pt_apply listPT
  · rw [List.length_replicate]; pt
  · pt_intro i hi; rw [List.getElem_replicate]; pt

@[pt_rule] theorem list_attach :
    CanPT (ALLP (α : Type u) [PRep α], ApplyP (@List.attach α)) := by
  pt_intro α _ _
  pt_apply listPT
  · rw [List.length_attach]; pt
  · pt_intro i hi; rw [List.getElem_attach]; pt

@[pt_rule] theorem list_set :
    CanPT (ALLP (α : Type u) [PRep α], ApplyP₃ (@List.set α)) := by
  pt_intro α _ _ _ _
  pt_apply listPT
  · rw [List.length_set]; pt
  · pt_intro i hi; rw [List.getElem_set]; pt

@[pt_rule] theorem list_range :
    CanPT (ApplyP List.range) := by
  pt_intro _
  pt_apply listPT
  · rw [List.length_range]; pt
  · pt_intro i hi; rw [List.getElem_range]; pt

@[pt_rule] theorem list_range' :
    CanPT (ApplyP₃ (@List.range')) := by
  pt_intro _ _ _
  pt_apply listPT
  · rw [List.length_range']; pt
  · pt_intro i hi; rw [List.getElem_range']; pt

@[pt_rule] theorem list_finRange :
    CanPT (ApplyP List.finRange) := by
  pt_intro _
  pt_apply listPT
  · rw [List.length_finRange]; pt
  · pt_intro i hi; rw [List.getElem_finRange]; pt

@[pt_rule] theorem list_eraseIdx :
    CanPT (ALLP (α : Type u) [PRep α], ApplyP₂ (@List.eraseIdx α)) := by
  pt_intro α _ _ _
  pt_apply listPT
  · rw [List.length_eraseIdx]; pt
  · pt_intro i hi; rw [List.getElem_eraseIdx]; pt

@[pt_rule] theorem list_zipIdx :
    CanPT (ALLP (α : Type u) [PRep α], ApplyP₂ (@List.zipIdx α)) := by
  pt_intro α _ _ _
  pt_apply listPT
  · rw [List.length_zipIdx]; pt
  · pt_intro i hi; rw [List.getElem_zipIdx]; pt

@[pt_rule] theorem list_map :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β],
      INPUTP l : List α, ALLP f : α → β,
      (INPUTP x, ALLP _ : x ∈ l, Get (f x)) ⟶ₚ Get (l.map f)) := by
  pt_intro α β _ _ l f h
  pt_apply listPT
  · rw [List.length_map]; pt
  · pt_intro i hi
    rw [List.getElem_map]
    pt_apply h _ (List.getElem_mem _)
    pt

@[pt_rule] theorem list_pmap :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β] (p : α → Prop),
      INPUTP l : List α, ALLP (f : ∀ x, p x → β) (h : ∀ x ∈ l, p x),
      (INPUTP x, ALLP (_ : x ∈ l) (e : p x), Get (f x e)) ⟶ₚ Get (l.pmap f h)) := by
  pt_intro α β _ _ p l f h g
  pt_apply listPT
  · rw [List.length_pmap]; pt
  · pt_intro i hi
    rw [List.getElem_pmap]
    pt_apply g _ (List.getElem_mem _)
    pt

@[pt_rule] theorem list_ofFn :
    CanPT (ALLP (α : Type u) [PRep α],
      INPUTP n : ℕ, ALLP f : Fin n → α,
      ApplyP f ⟶ₚ Get (List.ofFn f)) := by
  pt_intro α _ n f _
  pt_apply listPT
  · rw [List.length_ofFn]; pt
  · pt_intro i hi; rw [List.getElem_ofFn]; pt

@[pt_rule] theorem list_mapIdx :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β],
      INPUTP l : List α, ALLP f : ℕ → α → β,
      (INPUTP i : ℕ, ALLP h : i < l.length, Get (f i l[i])) ⟶ₚ Get (l.mapIdx f)) := by
  pt_intro α β _ _ l f _
  pt_apply listPT
  · rw [List.length_mapIdx]; pt
  · pt_intro i hi; rw [List.getElem_mapIdx]; pt

@[pt_rule] theorem list_zipWith :
    CanPT (ALLP (α : Type u) (β : Type v) (γ : Type w) [PRep α] [PRep β] [PRep γ],
      INPUTP (l : List α) (r : List β), ALLP f : α → β → γ,
      ApplyP₂ f ⟶ₚ Get (List.zipWith f l r)) := by
  pt_intro α β γ _ _ _ l r f _
  pt_apply listPT
  · rw [List.length_zipWith]; pt
  · pt_intro i hi; rw [List.getElem_zipWith]; pt

@[pt_rule] theorem list_zip :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β], ApplyP₂ (@List.zip α β)) := by
  unfold List.zip
  pt

@[pt_rule] theorem list_eq_nil :
    CanPT (ALLP (α : Type u) [PRep α], INPUTP l : List α, Get (l = [])) := by
  pt_intro α _ l
  rw [← List.length_eq_zero_iff]
  pt

@[pt_rule] theorem list_nil_eq :
    CanPT (ALLP (α : Type u) [PRep α], INPUTP l : List α, Get ([] = l)) := by
  pt_intro α _ l
  rw [eq_comm]; pt

@[pt_rule] theorem splitOn_list :
    CanPT (ALLP (α : Type u) [PRep α],
      INPUTP l : List α, ALLP A : PTask s,
        eCase (ALLP _ : l = [], A) ⟶ₚ
        eCase (INPUTP (x : α) (t : List α), ALLP _ : l = x::t, A) ⟶ₚ
        splitOnE l A) := by
  pt_intro α _ (l,hl) A n c
  pt_change A
  pt_cases h : l = []
  · pt
  · pt_apply n h pt_stop
  · obtain ⟨x,t,rfl⟩ := List.exists_cons_of_ne_nil h
    pt_apply c x t rfl pt_stop
    · pt_apply hl pt_fst
    · pt_apply hl pt_snd

@[pt_rule] theorem list_isEmpty :
    CanPT (ALLP (α : Type u) [PRep α], ApplyP (@List.isEmpty α)) := by
  pt_intro α _ l
  pt_destruct! l with [] [x t] <;> simp <;> pt

@[pt_rule] theorem list_head :
    CanPT (ALLP (α : Type u) [PRep α], ApplyP₂ (@List.head α)) := by
  pt_intro α _ l _
  rw [List.head_eq_getElem]
  pt

@[pt_rule] theorem list_getLast :
    CanPT (ALLP (α : Type u) [PRep α], ApplyP₂ (@List.getLast α)) := by
  pt_intro α _ l _
  rw [List.getLast_eq_getElem]
  pt

@[pt_rule] theorem list_head? :
    CanPT (ALLP (α : Type u) [PRep α], ApplyP (@List.head? α)) := by
  pt_intro α _ l
  rw [List.head?_eq_getElem?]
  pt

@[pt_rule] theorem list_getLast? :
    CanPT (ALLP (α : Type u) [PRep α], ApplyP (@List.getLast? α)) := by
  pt_intro α _ l
  rw [List.getLast?_eq_getElem?]
  pt

@[pt_rule] theorem list_eq :
    CanPT (ALLP (α : Type u) [PRep α], EqP α ⟶ₚ EqP (List α)) := by
  pt_intro α _ _ l r
  rw [List.ext_getElem_iff]
  pt

@[pt_rule] theorem list_mem :
    CanPT (ALLP (α : Type u) [PRep α], EqP α ⟶ₚ
      INPUTP (l : List α) (x : α), Get (x ∈ l)) := by
  pt_intro α _ _ l x
  rw [List.mem_iff_getElem]
  pt

@[pt_rule] theorem list_forall :
    CanPT (ALLP (α : Type u) [PRep α],
      INPUTP l : List α, ALLP p : (x : α) → x ∈ l → Prop,
      (INPUTP x, ALLP h, Get (p x h)) ⟶ₚ Get (∀ x h, p x h)) := by
  pt_intro α _ l p _
  pt_via (∀ (i : ℕ) (h : i < l.length), p l[i] (List.getElem_mem h))
  · pt
  · refine propext ⟨fun t x hx => ?_, fun t i h => t l[i] _⟩
    obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp hx
    exact t i h

@[pt_rule] theorem list_exists_proof :
    CanPT (ALLP (α : Type u) [PRep α],
      INPUTP l : List α, ALLP p : (x : α) → x ∈ l → Prop,
      (INPUTP x, ALLP h, Get (p x h)) ⟶ₚ Get (∃ x h, p x h)) := by
  pt_intro α _ l p _
  pt_via (¬ ∀ x h, ¬ p x h)
  · pt
  · simp

@[pt_rule] theorem list_exists :
    CanPT (ALLP (α : Type u) [PRep α],
      INPUTP l : List α, ALLP p : α → Prop,
      (INPUTP x, ALLP _ : x ∈ l, Get (p x)) ⟶ₚ Get (∃ x ∈ l, p x)) := by
  pt_intro α _ l p _
  pt_via (∃ x, ∃ _ : x ∈ l, p x)
  · pt
  · simp

/-- Find witness, no equality decider required. -/
theorem searchList :
    CanPT (ALLP (α : Type u) [PRep α],
      INPUTP l : List α, ALLP (p : α → Prop) (_ : ∃ x ∈ l, p x),
      (INPUTP x, ALLP _ : x ∈ l, Get (p x)) ⟶ₚ FINDP x, x ∈ l ∧ p x) := by
  pt_intro α _ l p ex test
  have h : ∃ i : ℕ, ∃ h : i < l.length, p l[i] := by
    obtain ⟨x,hx,hp⟩ := ex
    obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp hx
    exact ⟨i,h,hp⟩
  pt_obtain i hi := searchNat l.length (fun i h => p l[i]) h
  · pt
  · pt_intro i h
    pt_apply test l[i] (List.getElem_mem h)
    pt
  obtain ⟨h,hp⟩ := hi
  pt_use l[i]
  · pt
  · exact ⟨List.getElem_mem h,hp⟩

/-! ### Realizer choice -/

/-- Canonicalizable argument. The computer can fix a code per argument. -/
@[expose] def IndexP (α : Sort u) [PRep α] :=
  SOMEP enc : α → PWord, ApplyP enc ∧ₚ (ALLP x, Get (enc x) ⟶ₚ Get x)

theorem can_choose_index :
    CanPT (ALLP (α : Sort u) (enc : α → PWord) (β : α → Sort v) (A : ∀ x, β x → PTask s),
      (ALLP x, Get (enc x) ⟶ₚ SOMEP y, A x y) ⟶ₚ
      SOMEP f : ∀ x, β x, ALLP x, Get (enc x) ⟶ₚ A x (f x)) := by
  refine ⟨fun f => f, fun _ _ _ h => h, fun _ enc _ _ r h => ?_⟩
  choose f hf using fun x => h x (ULift.up (enc x)) rfl
  refine ⟨f, ?_⟩
  rintro x ⟨w⟩ (h : w = _)
  subst w
  exact hf x

@[pt_rule] theorem indexNat : CanPT (IndexP ℕ) := by
  pt_use PWord.unary
  pt_split
  · pt
  pt_intro x _
  pt_change Get (PWord.unary x)
  pt

@[pt_rule] theorem indexFin : CanPT (ALLP n, IndexP (Fin n)) := by
  pt_intro n
  pt_use fun x => PWord.unary x.val
  pt_split
  · pt
  pt_intro x _
  pt_change Get (PWord.unary x.val)
  pt

theorem can_choose :
    CanPT (ALLP (α : Sort u) [PRep α] (β : α → Sort v) (A : ∀ x, β x → PTask s),
      IndexP α ⟶ₚ (INPUTP x, SOMEP y, A x y) ⟶ₚ
      SOMEP f : ∀ x, β x, INPUTP x, A x (f x)) := by
  pt_intro α _ β A ix g
  pt_obtain i (enc) := ix
  pt_obtain f (alg) := can_choose_index α i β A
  · pt_intro x _
    pt_apply g x
    pt_apply enc pt_snd x
    pt
  pt_use f
  pt_intro x
  pt_apply alg x
  pt_apply enc pt_fst x
  pt

theorem can_choose_spec :
    CanPT (ALLP (α : Sort u) [PRep α] (β : α → Sort v) (p : ∀ x, β x → Prop)
      (A : ∀ x, β x → PTask s),
      IndexP α ⟶ₚ (INPUTP x, SOMEP y, Ensure (p x y) (A x y)) ⟶ₚ
      SOMEP f : ∀ x, β x, Ensure (∀ x, p x (f x)) (INPUTP x, A x (f x))) := by
  pt_intro α _ β p A _ g
  pt_obtain f (alg) := can_choose α (fun x => Subtype (p x)) (fun x y => A x y.val)
  · pt
  · pt_intro x
    pt_obtain y hy (h) := g x
    · pt
    pt_use ⟨y, hy⟩
    pt_apply h
  pt_use fun x => (f x).val
  pt_split
  · pt_apply alg
  · exact fun x => (f x).property

theorem can_choose_find :
    CanPT (ALLP (α : Sort u) [PRep α] (β : α → Type v) [∀ x, PRep (β x)] (p : ∀ x, β x → Prop),
      IndexP α ⟶ₚ (INPUTP x, FINDP y, p x y) ⟶ₚ
      SOMEP f : ∀ x, β x, Ensure (∀ x, p x (f x)) (ApplyP f)) := by
  pt_intro α _ β _ p _ g
  pt_apply can_choose_spec α β p (fun _ y => Get y)
  · pt
  · pt_apply g

theorem can_list_choose :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β]
      (p : α → β → Prop), INPUTP l : List α,
      (INPUTP x, ALLP _ : x ∈ l, FINDP y, p x y) ⟶ₚ
      FINDP ys, List.Forall₂ p l ys) := by
  pt_intro α β _ _ p l g
  pt_obtain f hf := can_choose_find (Fin l.length) (fun _ => β) (fun i => p (l.get i))
  · pt
  · pt_intro i
    pt_apply g (l.get i) (List.get_mem ..)
    pt
  pt_use List.ofFn f
  · pt
  · rw [List.forall₂_iff_get]
    simp
    exact fun i hi => hf ⟨i,hi⟩

/-! ### Bounds -/

theorem packList_size {l : List (PTask wₚ)} {w : PWord}
    (hw : (PackListP l).accepts w) {b : ℕ}
    (h : ∀ A ∈ l, ∀ v, A.accepts v → v.size ≤ b) :
    w.size ≤ l.length * (b+1) + 1 := by
  induction l generalizing w with
  | nil => rw [show w = _ from hw]; simp
  | cons A t ih =>
    obtain ⟨x,y,hx,hy,rfl⟩ := hw
    have h1 := h A (by simp) x hx
    have h2 := ih hy fun C hC => h C (List.mem_cons_of_mem _ hC)
    rw [PWord.size_pair,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem shortPackList :
    CanPT (ALLP l : List (PTask wₚ),
      Little l.length ⟶ₚ
      (ALLP (A : PTask wₚ) (_ : A ∈ l), ShortTask A) ⟶ₚ
      ShortTask (PackListP l)) := by
  pt_intro l _ S w hw
  pt_obtain v hv := asWord (ALLP (A : PTask wₚ) (_ : A ∈ l), ShortTask A)
  · pt_apply S pt_stop
  pt_apply little_le _ (l.length*(v.len+1)+1) pt_arrow
    (packList_size hw (fun A hA x hx => little_size (hv A hA x hx)))
  pt

theorem shortListMem :
    CanPT (ALLP (α : Type u) [PRep α] (l : List α),
      Little l.length ⟶ₚ (ALLP (x : α) (_ : x ∈ l), ShortP x) ⟶ₚ ShortP l) := by
  pt_intro α _ l _ _
  pt_change ShortTask (PackListP (l.map Get))
  pt_apply shortPackList
  · rw [List.length_map]; pt
  · pt_intro A h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    pt

/-- To bound a list, bound its length and bound each element given the index.

This rule subsumes list CompactP. -/
@[pt_rule] theorem shortList :
    CanPT (ALLP (α : Type u) [PRep α] (l : List α),
      Little l.length ⟶ₚ
      (INPUTP i : ℕ, ALLP h : i < l.length, ShortP l[i]) ⟶ₚ ShortP l) := by
  pt_intro α _ l len S
  pt_apply shortListMem
  · pt
  pt_obtain n hn := len
  pt_intro x hx
  obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp hx
  pt_intro w hw
  pt_apply gatherPT n
    (fun i => {p : (_ : i < l.length) ×' PWord // CodeP (l[i]'p.1) p.2})
    (fun _ p => p.val.2.size) i (by omega) ⟨⟨h,w⟩,hw⟩
  · pt
  · pt_intro j _ p
    pt_apply S j p.val.1 _ p.property
    pt

example : CanPT (ALLP (α : Type u) [PRep α],
    CompactP α ⟶ₚ CompactP (List α)) := by pt

/-- Union bound: give item-wise bound algorithm, get simultaneous bound. -/
theorem gatherList :
    CanPT (ALLP (α : Type u) [PRep α] (β : α → Sort v) (f : ∀ x, β x → ℕ),
      INPUTP l : List α,
      (INPUTP x : α, ALLP (_ : x ∈ l) (y : β x), Little (f x y)) ⟶ₚ
      ALLP (x : α) (_ : x ∈ l) (y : β x), Little (f x y)) := by
  pt_intro α _ β f l h x hx y
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  pt_apply gatherPT l.length (fun i => (h : i < l.length) ×' β l[i]) (fun _ p => f _ p.2)
    i hi.le ⟨hi,y⟩
  · pt
  · pt_intro j _ p
    pt_apply h _ (List.getElem_mem _) p.2
    pt

theorem gatherShortList :
    CanPT (ALLP (α : Type u) [PRep α] (A : α → PTask wₚ),
      INPUTP l : List α,
      (INPUTP x, ALLP _ : x ∈ l, ShortTask (A x)) ⟶ₚ
      ALLP (x : α) (_ : x ∈ l), ShortTask (A x)) := by
  pt_intro α _ A l h x hx w hw
  pt_apply gatherList α (fun x => {w // (A x).accepts w}) (fun _ w => w.val.size)
    l x hx ⟨w,hw⟩
  · pt
  · pt_intro y hy p
    pt_apply h y hy _ p.property
    pt

/-! ### List induction -/

/-- Induct over suffixes of given list, with short state. -/
theorem listIndPT :
    CanPT (ALLP (α : Type u) [PRep α] (A : List α → PTask wₚ),
      INPUTP l : List α,
      A [] ⟶ₚ
      (INPUTP (x : α) (t : List α), ALLP _ : x :: t <:+ l,
        A t ⟶ₚ A (x::t)) ⟶ₚ
      (INPUTP t : List α, ALLP _ : t <:+ l, ShortTask (A t)) ⟶ₚ A l) := by
  pt_intro α _ A l init step bound
  pt_have r := loopPT l.length
    (fun i => A (l.drop (l.length - i))) pt_arrow pt_arrow pt_arrow pt_stop
  · pt
  · rw [Nat.sub_zero,List.drop_length]
    pt_apply init pt_stop
  · pt_intro i hi state
    have h : l.length - (i+1) < l.length := by omega
    have suffix_ok := List.drop_suffix (l.length - (i+1)) l
    rw [List.drop_eq_getElem_cons h,
      show l.length - (i+1)+1 = l.length - i by omega] at suffix_ok ⊢
    pt_apply step _ _ suffix_ok pt_arrow pt_stop
    · pt
    · pt
    · pt_apply state pt_stop
  · pt_intro i _
    pt_apply bound _ (List.drop_suffix ..)
    pt
  rw [Nat.sub_self,List.drop_zero] at r
  pt_apply r pt_stop

/-- Deterministic. -/
theorem listIterPT :
    CanPT (ALLP (α : Type u) [PRep α] (β : Type v) [PRep β] (f : List α → β),
      INPUTP l : List α,
      Get (f []) ⟶ₚ
      (INPUTP (x : α) (t : List α), ALLP _ : x :: t <:+ l,
        Get (f t) ⟶ₚ Get (f (x::t))) ⟶ₚ
      (INPUTP t : List α, ALLP _ : t <:+ l, ShortP (f t)) ⟶ₚ Get (f l)) := by
  pt_intro α _ β _ f l _ _ _
  pt_apply listIndPT α (fun t => Get (f t)) l <;> pt

/-! ### Flatten -/

private theorem list_nat_bound {l : List ℕ} {w : PWord}
    (h : CodeP l w) : l.sum ≤ w.size := by
  induction l generalizing w with
  | nil => simp
  | cons x t ih =>
    change (Get x ⋏ₚ Get t).accepts w at h
    obtain ⟨a,b,(ha : a = _),hb,rfl⟩ := h
    rw [List.sum_cons,PWord.size_pair,ha,PWord.size_unary]
    have := ih hb
    omega

@[pt_rule] theorem list_nat_sum :
    CanPT (INPUTP l : List ℕ, Get l.sum) := by
  pt_intro l
  pt_apply listIterPT ℕ ℕ List.sum l
  · pt
  · rw [List.sum_nil]; pt
  · pt_intro x t _ _
    rw [List.sum_cons]; pt
  · pt_intro t _
    pt_apply short_nat
    pt_obtain w hw := asWord (Get t)
    · pt
    pt_apply little_le _ w.size pt_arrow (list_nat_bound hw)
    pt

private theorem flatten_length :
    CanPT (ALLP (α : Type u) [PRep α],
      INPUTP l : List (List α), Get l.flatten.length) := by
  pt_intro α _ l
  rw [List.length_flatten]
  pt

@[pt_rule] theorem list_flatten :
    CanPT (ALLP (α : Type u) [PRep α], ApplyP (@List.flatten α)) := by
  pt_intro α _ l
  pt_apply listPT
  · pt_apply flatten_length; pt
  pt_intro i hi
  let p := fun k => (l.take k).flatten.length ≤ i
  let j := Nat.findGreatest p l.length
  have h : p j := Nat.findGreatest_spec (Nat.zero_le _) (by simp [p])
  unfold p at h
  have lt : j < l.length := by
    refine lt_of_le_of_ne (Nat.findGreatest_le _) ?_
    intro e
    rw [e,List.take_length] at h
    omega
  have take : l.take (j+1) = l.take j ++ [l[j]] := by
    rw [List.take_add_one,List.getElem?_eq_getElem lt]; rfl
  have len : i - (l.take j).flatten.length < l[j].length := by
    have g : ¬ p (j+1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self _) lt
    unfold p at g
    rw [take,List.flatten_append,List.flatten_singleton,List.length_append] at g
    omega
  pt_via (l[j])[i - (l.take j).flatten.length]
  · pt_have : Get j
    · unfold j p
      pt [flatten_length]
    pt [flatten_length]
  · have eq : l.flatten = (l.take j).flatten ++ (l[j] ++ (l.drop (j+1)).flatten) := by
      conv => lhs; rw [← List.take_append_drop (j+1) l]
      rw [List.flatten_append,take,List.flatten_append,List.flatten_singleton,List.append_assoc]
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hi, eq,
      List.getElem?_append_right h, List.getElem?_append_left len,
      List.getElem?_eq_getElem len]

@[pt_rule] theorem list_flatMap :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β],
      INPUTP l : List α, ALLP f : α → List β,
      (INPUTP x, ALLP _ : x ∈ l, Get (f x)) ⟶ₚ Get (l.flatMap f)) := by
  pt_intro α β _ _ l f _
  rw [List.flatMap_def]
  pt

@[pt_rule] theorem option_toList :
    CanPT (ALLP (α : Type u) [PRep α], ApplyP (@Option.toList α)) := by
  pt_intro α _ x
  pt_destruct! x with [] [a] <;> simp <;> pt

@[pt_rule] theorem list_filterMap :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β],
      INPUTP l : List α, ALLP f : α → Option β,
      (INPUTP x, ALLP _ : x ∈ l, Get (f x)) ⟶ₚ Get (l.filterMap f)) := by
  pt_intro α β _ _ l f _
  pt_via l.flatMap (fun x => (f x).toList)
  · pt
  · suffices ∀ t : List α, t.flatMap (fun x => (f x).toList) = t.filterMap f from this l
    intro t; induction t with
    | nil => rfl
    | cons x t ih => rw [List.filterMap_cons,List.flatMap_cons,ih]; cases f x <;> simp

@[pt_rule] theorem list_filter :
    CanPT (ALLP (α : Type u) [PRep α],
      INPUTP l : List α, ALLP f : α → Bool,
      (INPUTP x, ALLP _ : x ∈ l, Get (f x)) ⟶ₚ Get (l.filter f)) := by
  pt_intro α _ l f _
  pt_via l.filterMap (fun x => if f x then some x else none)
  · pt
  · generalize l = t
    induction t with
    | nil => rfl
    | cons x t ih =>
      rw [List.filterMap_cons,List.filter_cons,ih]
      cases f x <;> rfl

@[pt_rule] theorem list_all :
    CanPT (ALLP (α : Type u) [PRep α],
      INPUTP l : List α, ALLP f : α → Bool,
      (INPUTP x, ALLP _ : x ∈ l, Get (f x)) ⟶ₚ Get (l.all f)) := by
  classical
  pt_intro α _ l f _
  pt_via decide (∀ x ∈ l, f x)
  · pt
  · rw [Bool.eq_iff_iff,decide_eq_true_eq,List.all_eq_true]

@[pt_rule] theorem list_any :
    CanPT (ALLP (α : Type u) [PRep α],
      INPUTP l : List α, ALLP f : α → Bool,
      (INPUTP x, ALLP _ : x ∈ l, Get (f x)) ⟶ₚ Get (l.any f)) := by
  classical
  pt_intro α _ l f _
  pt_via decide (∃ x ∈ l, f x)
  · pt
  · rw [Bool.eq_iff_iff,decide_eq_true_eq,List.any_eq_true]

@[pt_rule] theorem list_find? :
    CanPT (ALLP (α : Type u) [PRep α],
      INPUTP l : List α, ALLP f : α → Bool,
      (INPUTP x, ALLP _ : x ∈ l, Get (f x)) ⟶ₚ Get (l.find? f)) := by
  pt_intro α _ l f _
  pt_via (l.filter f).head?
  · pt
  · simp

@[pt_rule] theorem list_findIdx :
    CanPT (ALLP (α : Type u) [PRep α],
      INPUTP l : List α, ALLP f : α → Bool,
      (INPUTP x, ALLP _ : x ∈ l, Get (f x)) ⟶ₚ Get (l.findIdx f)) := by
  pt_intro α _ l f hf
  pt_apply listIterPT α ℕ (List.findIdx f) l
  · pt
  · simp; pt
  · pt_intro x t h _
    have : x ∈ l := h.subset (by simp)
    rw [List.findIdx_cons]
    pt
  · pt_intro t _
    pt_apply short_nat
    pt_apply little_le _ _ pt_arrow List.findIdx_le_length
    pt

@[pt_rule] theorem list_idxOf :
    CanPT (ALLP (α : Type u) [PRep α] [BEq α] [LawfulBEq α],
      EqP α ⟶ₚ INPUTP (l : List α) (x : α), Get (l.idxOf x)) := by
  pt_intro α _ _ _ _ l x
  unfold List.idxOf
  pt

@[pt_rule] theorem list_dedup :
    CanPT (ALLP (α : Type u) [PRep α] [DecidableEq α],
      EqP α ⟶ₚ INPUTP l : List α, Get l.dedup) := by
  pt_intro α _ _ _ l
  pt_via (l.mapIdx (fun i x => if x ∈ l.drop (i+1) then [] else [x])).flatten
  · pt
  · generalize l = t
    induction t with
    | nil => simp
    | cons x t ih =>
      rw [List.dedup_cons,List.mapIdx_cons,List.flatten_cons]
      simp only [List.drop_succ_cons,List.drop_zero]
      split <;> simp <;> exact ih

@[pt_rule] theorem list_nodup :
    CanPT (ALLP (α : Type u) [PRep α],
      EqP α ⟶ₚ INPUTP l : List α, Get l.Nodup) := by
  classical
  pt_intro α _ _ l
  rw [← List.dedup_eq_self]
  pt

@[pt_rule] theorem list_singleton :
    CanPT (ALLP (α : Type u) [PRep α],
      INPUTP x : α, Get ({x} : List α)) := by
  pt_intro α _ x
  pt_change Get [x]
  pt

end OAI.NumberTheory.Transcendence.PeriodRelations.Polytime
