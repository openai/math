module

public import OAI.NumberTheory.Transcendence.Eff.ListOps

/-!
# Semidecision and search

* `semi` asks to compute a semidecision (r.e. predicate).
* `enumerate`: task of effectively enumerating a type.
* `can_semi_exists`: existential quantification over an enumerated type.
* `can_search`: find a witness for such an existential.
* `can_or_cases`, `can_decide_semi`: branching or deciding by parallel semidecision.

Manual tactics here (`eff_search`, `eff_search_eq`, `eff_or`,
`eff_true_semi`, `eff_false_semi`, `eff_semi_via`) supplement
those in Tactic.lean and Basic.lean.
-/

public section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

/-! ### Semidecidable = existential over a decidable predicate -/

open Nat.Partrec (Code)

/-- A bounded-time test. -/
def haltBy (i k : ℕ) : Prop :=
  ((Denumerable.ofNat Code i).evaln k 0).isSome

theorem dom_iff_haltBy (i : ℕ) : (ueval i 0).Dom ↔ ∃ k, haltBy i k := by
  rw [ueval_spec, Part.dom_iff_mem]
  simp only [Code.evaln_complete, haltBy, Option.isSome_iff_exists, Option.mem_def]
  exact exists_comm

@[effect] theorem eff_haltBy : Eff haltBy := by
  have he : Computable₂ (fun i k => (Denumerable.ofNat Code i).evaln k 0) :=
    (Code.primrec_evaln.to_comp.comp
      ((Computable.snd.pair ((Computable.ofNat Code).comp .fst)).pair (.const 0))).to₂

  have effCode : Eff (fun i k => Encodable.encode ((Denumerable.ofNat Code i).evaln k 0)) :=
    eff_nat₂ (Computable.encode.comp he).to₂
  eff_intro i k
  eff_via Encodable.encode ((Denumerable.ofNat Code i).evaln k 0) ≠ 0
  · eff
  · unfold haltBy
    cases ((Denumerable.ofNat Code i).evaln k 0) <;> simp

/-- Turn any solution of a semi into a decidable predicate. If it's a
solution for multiple semis (necessarily equivalent), we get the
specification simultaneously. No need to even know a solution exists
(if α is empty). -/
theorem can_semi_test_all :
    Can (ALL (α : Sort u) (p : α → Prop), (ALL x, semi (p x)) ⟶ₑ
      FIND q : ℕ → Prop, ∀ x, p x ↔ ∃ k, q k) := by
  eff_intro α p h
  eff_obtain i hi := can_thunk (ALL x, semi (p x))
  · eff_apply h
  eff_use haltBy i
  · eff
  · intro x
    exact (show _ ↔ _ from hi x).symm.trans (dom_iff_haltBy i)

theorem can_semi_test :
    Can (ALL p : Prop, semi p ⟶ₑ FIND q : ℕ → Prop, p ↔ ∃ k, q k) := by
  eff_intro p _
  eff_obtain q h := can_semi_test_all Unit (fun _ => p)
  · eff
  eff_use q
  · eff
  · exact h ()

set_option backward.isDefEq.respectTransparency false in
theorem can_semi_of_test : Can (INPUT p : ℕ → Prop, semi (∃ k, p k)) := by
  let test (i k : ℕ) := (feedNat (ueval i 0) k).map (fun n => decide (n = 1))
  have ht : Partrec₂ test :=
    ((partrec_feedNat (partrec_ueval.comp .fst (.const 0)) .snd).map
      (Primrec.eq.decide.to_comp.comp .snd (.const 1)).to₂).to₂
  obtain ⟨c,hc⟩ := exists_ueval (Partrec.rfind ht)
  refine ⟨Part.some (Encodable.encode c), ?_⟩
  intro p arg ha
  rw [callE_some, ueval_encode, show c.eval arg.num = _ from hc arg.num]
  classical
  have e (k : ℕ) : test arg.num k = Part.some (decide (p k)) := by
    dsimp only [test]
    rw [arg.spec]
    have h : Solves (getE (p k)) (feedNat arg.out k) := solves_feedNat (ha k)
    by_cases hp : p k
    · rw [getE_true hp] at h
      rw [show feedNat arg.out k = Part.some 1 from h]
      simp [hp]
    · rw [getE_false hp] at h
      rw [show feedNat arg.out k = Part.some 0 from h]
      simp [hp]
  change (Nat.rfind _).Dom ↔ _
  simp [Nat.rfind_dom, e]


namespace Tactic

theorem viaSemi (s : EEnv) (e : EProg) (p q : Prop)
    (h : Runs s e (semi q)) (eqn : q ↔ p) : Runs s e (semi p) :=
  (propext eqn) ▸ h

open Lean Meta Elab Lean.Elab.Tactic in
/-- For semidecision, reduce to equivalent problem. -/
elab &"eff_semi_via " q:term : tactic => holeTactic fun hole => do
  let some a ← withDefault <| whnfUntil hole.task ``semi
    | throwError "expected semi"
  let p := a.appArg!
  let (q, gs) ← elabWithHoles q (mkSort 0)
  let g ← mkHole hole.env hole.slot (mkApp (mkConst ``semi) q) (← hole.goal.getTag)
  let h ← hole.newProof (mkApp2 (mkConst ``Iff) q p)
  setProof hole.goal <| mkApp6 (mkConst ``viaSemi) hole.env (mkMVar hole.slot)
    p q (mkMVar g.goal) h
  return gs ++ [g.goal, h.mvarId!]

end Tactic

@[effect low] theorem can_semi_of_decide :
    Can (ALL p : Prop, getE p ⟶ₑ semi p) := by
  eff_intro p _
  eff_semi_via ∃ _ : ℕ, p
  · eff_apply can_semi_of_test
    eff
  · simp

/-- For a semi goal when the proposition is true. -/
macro &"eff_true_semi" : tactic => `(tactic| (eff_apply can_semi_of_decide; eff_true))

/-- For a semi goal when the proposition is false. -/
macro &"eff_false_semi" : tactic => `(tactic| (eff_apply can_semi_of_decide; eff_false))


/-! ### Logic -/

/-- Projecting out an invisible existential. If a single algorithm is
correct for each of the semis, transcode to a common test, then check
also nonemptiness. -/
theorem can_semi_exists_uniform :
    Can (ALL (α : Sort u) (p : α → Prop),
      semi (Nonempty α) ⟶ₑ (ALL x, semi (p x)) ⟶ₑ semi (∃ x, p x)) := by
  eff_intro α p _ h
  eff_obtain q hq := can_semi_test (Nonempty α)
  · eff
  eff_obtain r hr := can_semi_test_all α p
  · eff_apply h
  eff_semi_via ∃ n : ℕ, q n.unpair.1 ∧ r n.unpair.2
  · eff_apply can_semi_of_test
    eff
  · constructor
    · rintro ⟨_, h1, h2⟩
      obtain ⟨x⟩ := hq.mpr ⟨_, h1⟩
      exact ⟨x, (hr x).mpr ⟨_, h2⟩⟩
    · rintro ⟨x,hx⟩
      obtain ⟨n,hn⟩ := hq.mp ⟨x⟩
      obtain ⟨k,hk⟩ := (hr x).mp hx
      exact ⟨Nat.pair n k, by simp [hn,hk]⟩

@[effect] theorem can_semi_exists_proof :
    Can (ALL (p : Prop) (q : p → Prop),
      semi p ⟶ₑ (ALL h, semi (q h)) ⟶ₑ semi (∃ h, q h)) := by
  eff_intro p q _ h
  eff_apply can_semi_exists_uniform
  · eff_semi_via p
    · eff
    · simp
  eff_apply h


@[effect] theorem can_semi_and :
    Can (ALL p q : Prop,
      semi p ⟶ₑ (ALL _ : p, semi q) ⟶ₑ semi (p ∧ q)) := by
  eff_intro p q _ _
  eff_semi_via ∃ _ : p, q
  · eff
  · simp

@[effect] theorem can_semi_imp :
    Can (ALL (p : Prop) (q : p → Prop),
      semi (¬p) ⟶ₑ (ALL h, semi (q h)) ⟶ₑ semi (∀ h, q h)) := by
  eff_intro p q _ h
  eff_obtain t ht := can_semi_test (¬p)
  · eff
  eff_obtain u hu := can_semi_test_all p q
  · eff_apply h
  eff_semi_via ∃ n, t n ∨ u n
  · eff_apply can_semi_of_test
    eff
  · rw [exists_or, ← ht]
    by_cases hp : p
    · simpa [hp] using (hu hp).symm
    · simp [hp]

@[effect] theorem can_semi_or :
    Can (ALL p q : Prop, semi p ⟶ₑ (ALL _ : ¬p, semi q) ⟶ₑ semi (p ∨ q)) := by
  eff_intro p q _ h
  eff_semi_via ¬p → q
  · eff_apply can_semi_imp
    · rw [not_not]
      eff
    eff_apply h
  · tauto

@[effect] theorem can_semi_not_not :
    Can (ALL p : Prop, semi p ⟶ₑ semi (¬¬p)) := by
  eff_intro p _
  rw [not_not]
  eff

/-! ### Dovetailing for natural numbers -/

theorem can_semi_test_nat :
    Can (ALL p : ℕ → Prop, (INPUT n, semi (p n)) ⟶ₑ
      FIND q : ℕ → ℕ → Prop, ∀ n, p n ↔ ∃ k, q n k) := by
  eff_intro p _
  eff_apply can_choose_find ℕ (fun _ => ℕ → Prop) (fun n q => p n ↔ ∃ k, q k)
  · eff
  eff_intro n
  eff_apply can_semi_test
  eff

@[effect] theorem can_semi_exists_nat :
    Can (ALL p : ℕ → Prop, (INPUT n, semi (p n)) ⟶ₑ semi (∃ n, p n)) := by
  eff_intro p g
  eff_obtain q h := can_semi_test_nat p
  · eff_apply g
  eff_semi_via ∃ i : ℕ, q i.unpair.1 i.unpair.2
  · eff_apply can_semi_of_test
    eff
  · constructor
    · rintro ⟨i,hi⟩
      exact ⟨_, (h _).mpr ⟨_,hi⟩⟩
    · rintro ⟨n,hn⟩
      obtain ⟨k,hk⟩ := (h n).mp hn
      exact ⟨Nat.pair n k, by simpa⟩


/-! ### Parallel cases -/

theorem can_or_cases :
    Can (ALL (p q : Prop) (_ : p ∨ q) (A : ETask),
      semi p ⟶ₑ semi q ⟶ₑ (ALL _ : p, A) ⟶ₑ (ALL _ : q, A) ⟶ₑ A) := by
  classical
  eff_intro p q h A _ _ left right
  eff_obtain u hu := can_semi_test p
  · eff
  eff_obtain v hv := can_semi_test q
  · eff
  have hex : ∃ n, u n ∨ v n := by rw [exists_or, ← hu, ← hv]; exact h
  eff_cases h' : u (Nat.find hex)
  · eff
  · eff_apply left (hu.mpr ⟨_, h'⟩)
  · eff_apply right (hv.mpr ⟨_, (Nat.find_spec hex).resolve_left h'⟩)

/-- Branch by two semidecisions. Leaves goals: prove disjunction,
semidecide left, semidecide right, two algorithm branches. -/
macro &"eff_or " x:Lean.binderIdent " : " p:term " | "
    y:Lean.binderIdent " : " q:term : tactic =>
  `(tactic|
    (eff_apply can_or_cases ($p) ($q) _ _ eff_arrow eff_arrow eff_arrow eff_arrow eff_stop
     rotate_left 3
     eff_intro $x:binderIdent
     swap
     eff_intro $y:binderIdent
     swap
     rotate_right 3))


theorem can_decide_semi :
    Can (ALL p : Prop, semi p ⟶ₑ semi (¬p) ⟶ₑ getE p) := by
  eff_intro p _ _
  eff_or ht : p | hf : ¬p
  · exact Classical.em p
  · eff
  · eff
  · eff_true; exact ht
  · eff_false; exact hf

/-! ### Effective enumeration -/

/-- Constructor via slots with merely semidecidable occupancy. -/
theorem can_enumerate :
    Can (ALL (α : Sort u) [ERep α] (r : ℕ → α → Prop) (_ : ∀ x, ∃ n, r n x),
      (INPUT n, semi (∃ x, r n x)) ⟶ₑ
      (INPUT n, ALL (x : α) (_ : r n x), getE x) ⟶ₑ
      enumerate α) := by
  eff_intro α _ r cover occ gen
  eff_obtain q h := can_semi_test_nat (fun n => ∃ x, r n x)
  · eff_apply occ
  eff_use fun i x => q i.unpair.1 i.unpair.2 ∧ r i.unpair.1 x
  eff_split
  · eff_split
    · eff_intro i
      eff_via q i.unpair.1 i.unpair.2
      · eff
      · apply propext
        exact ⟨fun hi => by
          obtain ⟨x,hx⟩ := (h _).mpr ⟨_,hi⟩
          exact ⟨x,hi,hx⟩,
          fun ⟨_,hi,_⟩ => hi⟩
    · eff_intro i x hx
      eff_apply gen _ x hx.2
      eff
  · intro x
    obtain ⟨n,hn⟩ := cover x
    obtain ⟨k,hk⟩ := (h n).mp ⟨x,hn⟩
    exact ⟨Nat.pair n k, by simpa using And.intro hk hn⟩

@[effect] theorem can_semi_nonempty :
    Can (ALL (α : Type u) [ERep α], enumerate α ⟶ₑ semi (Nonempty α)) := by
  eff_intro α _ en
  eff_obtain r cover := en
  eff_semi_via ∃ n x, r n x
  · eff_apply can_semi_of_test
    eff
  · exact ⟨fun ⟨_,x,_⟩ => ⟨x⟩, fun ⟨x⟩ => by
      obtain ⟨n,hn⟩ := cover x; exact ⟨n,x,hn⟩⟩

theorem can_element :
    Can (ALL (α : Sort u) [ERep α] (_ : Nonempty α), enumerate α ⟶ₑ SOME x : α, getE x) := by
  classical
  eff_intro α _ ne en
  eff_obtain r cover (alg) := en
  have h : ∃ n x, r n x := by
    obtain ⟨x⟩ := ne
    obtain ⟨n,hn⟩ := cover x
    exact ⟨n,x,hn⟩
  obtain ⟨x,hx⟩ := Nat.find_spec h
  eff_use x
  eff_apply alg eff_snd _ x hx
  eff


@[effect] theorem can_enum_subtype :
    Can (ALL (α : Type u) [ERep α] (p : α → Prop),
      enumerate α ⟶ₑ (INPUT x, semi (p x)) ⟶ₑ enumerate (Subtype p)) := by
  eff_intro α _ p en pos
  eff_obtain r cover (alg) := en
  eff_apply can_enumerate (Subtype p) (fun n x => r n x.val) (fun x => cover x.val)
  · eff_intro n
    eff_semi_via ∃ x : Subtype (r n), p x.val
    · eff_apply can_semi_exists_uniform
      · eff_semi_via ∃ x, r n x
        · eff_apply can_semi_of_decide
          eff
        · exact nonempty_subtype.symm
      eff_intro x
      eff_apply pos
      eff_apply alg eff_snd n x.val x.property
      eff
    · exact ⟨fun ⟨x,h⟩ => ⟨⟨x.val, h⟩, x.property⟩,
          fun ⟨x,h⟩ => ⟨⟨x.val,h⟩, x.property⟩⟩
  · eff_intro n x hx
    eff_change getE x.val
    eff_apply alg eff_snd n x.val hx
    eff

@[effect] theorem can_semi_exists :
    Can (ALL (α : Type u) [ERep α] (p : α → Prop),
      enumerate α ⟶ₑ (INPUT x, semi (p x)) ⟶ₑ semi (∃ x, p x)) := by
  eff_intro α _ p _ _
  eff_semi_via Nonempty (Subtype p)
  · eff
  · exact nonempty_subtype

theorem can_search :
    Can (ALL (α : Type u) [ERep α] (p : α → Prop) (_ : ∃ x, p x),
      enumerate α ⟶ₑ (INPUT x, semi (p x)) ⟶ₑ FIND x, p x) := by
  eff_intro α _ p hex _ _
  eff_obtain x := can_element (Subtype p) (nonempty_subtype.mpr hex)
  · eff
  eff_use x.val
  · eff
  · exact x.property

theorem can_search_eq :
    Can (ALL (α : Type u) [ERep α] (x : α) (p : α → Prop) (_ : ∀ y, p y ↔ y = x),
      enumerate α ⟶ₑ (INPUT y, semi (p y)) ⟶ₑ getE x) := by
  eff_intro α _ x p h _ _
  eff_obtain y hy := can_search α p ⟨x, (h x).mpr rfl⟩
  · eff
  · eff
  rw [← (h y).mp hy]
  eff

/-- On FIND goal, search enumeration. Leaves existence proof,
enumeration task, semidecision task. -/
macro &"eff_search" : tactic => `(tactic| eff_apply can_search)

/-- On `getE x`, compute by search with the given characterization.
Leaves equivalence proof, enumeration task, semidecision task. -/
macro &"eff_search_eq " p:term : tactic =>
  `(tactic| eff_apply can_search_eq _ _ ($p) _ eff_arrow eff_arrow eff_stop)


/-! ### Composing enumerations -/

theorem can_enum_surj :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β] (f : α → β)
      (_ : Function.Surjective f),
      enumerate α ⟶ₑ getE f ⟶ₑ enumerate β) := by
  eff_intro α β _ _ f surj en _
  eff_obtain r cover (alg) := en
  eff_use fun n y => ∃ x, r n x ∧ f x = y
  eff_split
  · eff_split
    · eff_intro n
      eff_via ∃ x, r n x
      · eff
      · exact propext ⟨fun ⟨x,h⟩ => ⟨_,x,h,rfl⟩, fun ⟨_,x,h,_⟩ => ⟨x,h⟩⟩
    · eff_intro n y hy
      obtain ⟨x,hx,rfl⟩ := hy
      eff_have := alg eff_snd n x hx
      · eff
      eff
  · intro y
    obtain ⟨x,rfl⟩ := surj y
    obtain ⟨n,hn⟩ := cover x
    exact ⟨n,x,hn,rfl⟩

/-- Any enumeration yields one with a canonical index function (on a
possibly larger type, to allow for repetition). -/
theorem can_enum_cover :
    Can (ALL (α : Type u) [ERep α], enumerate α ⟶ₑ
      SOME (β : Type u) [ERep β] (f : β → α),
        ensureE (Function.Surjective f) (enumerate β ∧ₑ indexable β ∧ₑ getE f)) := by
  eff_intro α _ en
  eff_obtain r cover (alg) := en

  let β := {p : ℕ × α // r p.1 p.2}
  eff_have dec : ALL b : β, getE b.val.1 ⟶ₑ getE b
  · eff_intro b _
    eff_change getE b.val.1 ∧ₑ getE b.val.2
    eff_split
    · eff
    eff_apply alg eff_snd b.val.1 b.val.2 b.property
    eff
  eff_use β
  eff_use inferInstance
  eff_use fun b => b.val.2
  eff_split
  · eff_split
    · eff_use fun n b => b.val.1 = n
      eff_split
      · eff_split
        · eff_intro n
          eff_via ∃ x, r n x
          · eff
          · exact propext ⟨fun ⟨x,h⟩ => ⟨⟨(n,x),h⟩, rfl⟩, fun ⟨b,h⟩ =>
              ⟨b.val.2, h ▸ b.property⟩⟩
        · eff_intro n b hb
          eff_apply dec b
          rw [hb]
          eff
      · exact fun _ => ⟨_,rfl⟩
    eff_split
    · eff_use fun b => b.val.1
      eff_split
      · eff
      eff_apply dec
    eff
  · intro x
    obtain ⟨n,h⟩ := cover x
    exact ⟨⟨(n,x),h⟩, rfl⟩

theorem can_enum_sigma_index :
    Can (ALL (α : Type u) (β : α → Type v) [ERep α] [∀ x, ERep (β x)],
      indexable α ⟶ₑ enumerate α ⟶ₑ (INPUT x, enumerate (β x)) ⟶ₑ
      enumerate (Sigma β)) := by
  eff_intro α β _ _ ix en eb
  eff_obtain r cover (alg) := can_choose_spec α (fun x => ℕ → β x → Prop)
      (fun _ r => ∀ y, ∃ n, r n y)
      (fun x r => getE (fun n => ∃ y, r n y) ∧ₑ
        (INPUT n, ALL (y : β x) (_ : r n y), getE y))
  · eff
  · eff_apply eb
  eff_obtain i (key) := ix
  eff_apply can_enumerate (Sigma β)
    (fun n z => i z.1 = n.unpair.1 ∧ r z.1 n.unpair.2 z.2)
  · intro z
    obtain ⟨k,hk⟩ := cover z.1 z.2
    exact ⟨Nat.pair (i z.1) k, by simpa⟩
  · eff_intro n
    eff_semi_via ∃ x, i x = n.unpair.1 ∧ ∃ y, r x n.unpair.2 y
    · eff_apply can_semi_exists
      · eff
      eff_intro x
      eff_apply can_semi_of_decide
      eff
    · exact ⟨fun ⟨x,h,y,hy⟩ => ⟨⟨x,y⟩,h,hy⟩, fun ⟨z,h,hy⟩ => ⟨z.1,h,z.2,hy⟩⟩

  · eff_intro n z hz
    eff_have := key eff_snd z.1
    · rw [hz.1]
      eff
    eff_split
    · eff
    eff_apply alg z.1 eff_snd n.unpair.2 z.2 hz.2 <;> eff

@[effect] theorem can_enum_sigma :
    Can (ALL (α : Type u) (β : α → Type v) [ERep α] [∀ x, ERep (β x)],
      enumerate α ⟶ₑ (INPUT x, enumerate (β x)) ⟶ₑ
      enumerate (Sigma β)) := by
  eff_intro α β _ _ _ _
  eff_obtain γ _ f hf := can_enum_cover α
  · eff
  eff_apply can_enum_surj ((x : γ) × β (f x)) (Sigma β)
    (fun z => ⟨f z.1,z.2⟩)
  · rintro ⟨x,y⟩
    obtain ⟨x,rfl⟩ := hf x
    exact ⟨⟨x,y⟩,rfl⟩
  · eff_apply can_enum_sigma_index <;> eff
  eff

@[effect] theorem can_enum_nat : Can (enumerate ℕ) := by
  eff_use fun n x => x = n
  eff_split
  · eff_split
    · eff_intro _
      eff_true
      exact ⟨_,rfl⟩
    · eff_intro n x h
      rw [h]
      eff
  · exact fun x => ⟨x,rfl⟩

theorem can_enum_list_literal :
    Can (ALL (α : Type u) [ERep α] (l : List α) (_ : ∀ x, x ∈ l),
      getE l ⟶ₑ enumerate α) := by
  eff_intro α _ l hl _
  eff_use fun n x => ∃ h : n < l.length, l[n] = x
  eff_split
  · eff_split
    · eff_intro n
      eff_via n < l.length
      · eff
      · exact propext ⟨fun h => ⟨_,h,rfl⟩, fun ⟨_,h,_⟩ => h⟩
    · eff_intro n x h
      obtain ⟨_,rfl⟩ := h
      eff
  · exact fun x => List.getElem_of_mem (hl x)

@[effect low] theorem can_enum_of_list :
    Can (ALL (α : Type u) [ERep α], listAll α ⟶ₑ enumerate α) := by
  eff_intro α _ ls
  eff_obtain l hl := ls
  eff_apply can_enum_list_literal α l hl
  eff

@[effect] theorem can_enum_prod :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      enumerate α ⟶ₑ enumerate β ⟶ₑ enumerate (α × β)) := by
  eff_intro α β _ _ _ _

  eff_apply can_enum_surj (Sigma (fun _ : α => β)) (α × β) (fun z => (z.1,z.2))
  · exact fun p => ⟨⟨p.1,p.2⟩,rfl⟩
  · eff
  eff

@[effect] theorem can_enum_sum :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      enumerate α ⟶ₑ enumerate β ⟶ₑ enumerate (α ⊕ β)) := by
  eff_intro α β _ _ ea eb
  eff_obtain r hr (a) := ea
  eff_obtain s hs (b) := eb
  eff_use fun n z =>
    if n.unpair.1 = 0 then ∃ x, r n.unpair.2 x ∧ z = .inl x
    else ∃ y, s n.unpair.2 y ∧ z = .inr y
  eff_split
  · eff_split
    · eff_intro n
      eff_via if n.unpair.1 = 0 then ∃ x, r n.unpair.2 x else ∃ y, s n.unpair.2 y
      · eff
      · by_cases h : n.unpair.1 = 0 <;> simp [h]
    · eff_intro n z hz
      eff_cases h : n.unpair.1 = 0
      · eff
      · simp only [ite_eq_left h] at hz
        obtain ⟨x,hx,rfl⟩ := hz
        eff_apply can_sum_inl
        eff_apply a eff_snd _ x hx
        eff
      · simp only [ite_eq_right h] at hz
        obtain ⟨y,hy,rfl⟩ := hz
        eff_apply can_sum_inr
        eff_apply b eff_snd _ y hy
        eff

  · rintro (x|y)
    · obtain ⟨k,h⟩ := hr x
      exact ⟨Nat.pair 0 k, by simp [h]⟩
    · obtain ⟨k,h⟩ := hs y
      exact ⟨Nat.pair 1 k, by simp [h]⟩

@[effect] theorem can_enum_ulift :
    Can (ALL (α : Type u) [ERep α], enumerate α ⟶ₑ enumerate (ULift.{v} α)) := by
  eff_intro α _ _
  eff_apply can_enum_surj α (ULift.{v} α) ULift.up (fun x => ⟨x.down,rfl⟩) <;> eff

@[effect] theorem can_enum_option :
    Can (ALL (α : Type u) [ERep α], enumerate α ⟶ₑ enumerate (Option α)) := by
  eff_intro α _ _
  eff_have : enumerate Unit
  · eff_apply can_enum_list_literal Unit [()] (by simp)
    eff
  eff_apply can_enum_surj (Unit ⊕ α) (Option α) Sum.getRight?
  · rintro (_|x)
    · exact ⟨.inl (), rfl⟩
    · exact ⟨.inr x, rfl⟩
  · eff
  eff

@[effect] theorem can_enum_fin_pi :
    Can (INPUT n, ALL (β : Fin n → Type u) [∀ i, ERep (β i)],
      (INPUT i, enumerate (β i)) ⟶ₑ enumerate ((i : Fin n) → β i)) := by
  eff_apply can_nat_induction
  · eff_intro β _ _
    eff_apply can_enum_list_literal _ [fun i => i.elim0]
    · intro x
      apply List.mem_singleton.mpr
      funext i
      exact i.elim0
    · eff
  eff_intro n ih β _ allβ
  eff_have := ih (fun i => β i.succ)
  · eff
  eff_apply can_enum_surj (β 0 × ((i : Fin n) → β i.succ)) ((i : Fin (n+1)) → β i)
    (fun z => Fin.cons z.1 z.2)
  · intro f
    exact ⟨(f 0, Fin.tail f), Fin.cons_self_tail f⟩
  · eff
  eff

@[effect] theorem can_enum_list :
    Can (ALL (α : Type u) [ERep α], enumerate α ⟶ₑ enumerate (List α)) := by
  eff_intro α _ _
  eff_apply can_enum_surj (Σ n, Fin n → α) (List α) (fun z => List.ofFn z.2)
  · intro l
    exact ⟨⟨l.length,l.get⟩, List.ofFn_get l⟩
  · eff
  eff

/-- Existential quantification with a witness-*independent*
algorithm. -/
theorem can_decide_exists_uniform :
    Can (ALL (α : Sort u) (p : α → Prop),
      getE (Nonempty α) ⟶ₑ (ALL x, getE (p x)) ⟶ₑ getE (∃ x, p x)) := by
  eff_intro α p _ alg
  eff_cases h : Nonempty α
  · eff
  · have : ∃ x, p x ↔ ∃ y, p y := by
      by_cases e : ∃ x, p x
      · obtain ⟨x,hx⟩ := e
        exact ⟨x, iff_of_true hx ⟨x,hx⟩⟩
      · obtain ⟨x⟩ := h
        exact ⟨x, iff_of_false (fun hx => e ⟨x,hx⟩) e⟩
    obtain ⟨x,hx⟩ := this
    rw [← hx]
    eff_apply alg x
  eff_false
  exact fun ⟨x,_⟩ => h ⟨x⟩

@[effect low] theorem can_index_of_enum :
    Can (ALL (α : Type u) [ERep α],
      enumerate α ⟶ₑ decEqE α ⟶ₑ indexable α) := by
  classical
  eff_intro α _ en eq
  eff_obtain r cover (alg) := en
  eff_use fun x => Nat.find (cover x)
  eff_split
  · eff_intro x
    eff_apply can_nat_find
    eff_intro n
    eff_via ∃ y : Subtype (r n), y.val = x
    · eff_apply can_decide_exists_uniform
      · rw [nonempty_subtype]
        eff_apply alg eff_fst n
        eff
      eff_intro y
      eff_apply eq y.val x
      · eff_apply alg eff_snd n y.val y.property
        eff
      eff
    · simp
  · eff_intro x _
    eff_apply alg eff_snd _ x (Nat.find_spec (cover x))
    eff

example : Eff (fun R : ℕ → Prop => semi (∃ x, R x ∨ R (x+1))) := by eff
example : Can (FIND n : ℕ, n > 6) := by
  eff_search
  · exact ⟨7, by decide⟩
  · eff
  · eff
example : Eff (fun x : ℕ => x+2) := by
  eff_intro x
  eff_search_eq fun n => n+1 = x+3
  · intro; omega
  · eff
  · eff

end OAI.NumberTheory.Transcendence.Effective
